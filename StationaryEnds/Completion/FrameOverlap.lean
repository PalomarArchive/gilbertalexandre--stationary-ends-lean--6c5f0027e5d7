module

public import StationaryEnds.Completion.FrameSectors
public import StationaryEnds.Completion.OrbitOscillation

/-!
# Comparison of transported coframes on an angular overlap

Two non-obtuse chords connect a point in the overlap to the anchor
ray, with radii at least half the initial radius throughout. A maximum
along each chord absorbs the small coefficient multiplying the unknown
difference. The covariant derivative equation then propagates the
resulting rate to all orders.
-/

@[expose] public section

namespace StationaryEnds.Completion

open MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff

set_option maxSynthPendingDepth 6


namespace Frame

open Elliptic Coupled.Ernst
open scoped RealInnerProductSpace

variable {x y z : R3} {R : ℝ}

theorem segment_orthogonal (hR : 0 < R) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hx' : x ∈ overlap) (hy' : ∀ i : Fin 3, i ≠ 2 → y i = 0)
    (hp : 0 ≤ ⟪x,y⟫) (hz : z ∈ segment ℝ x y) :
    R/2 ≤ ‖z‖ ∧ z ∈ overlap := by
  have hm := Orbit.chord hR hx.ge hy.ge hp hz
  refine ⟨hm,?_⟩
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  have hle : s * ‖x‖ ≤ ‖s • x + t • y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
      Real.norm_of_nonneg hs]
    linarith [show 0 ≤ s * (t * ⟪x,y⟫) by positivity,sq_nonneg ‖t • y‖]
  have hsec (i : Fin 3) (hi : i ≠ 2) (h : x ∈ sector (ev i)) :
      s • x + t • y ∈ sector (ev i) := by
    rw [mem_sector_iff] at h ⊢
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hy' i hi,mul_zero,add_zero]
    rcases hs.eq_or_lt with hs|hs
    · subst s
      rw [zero_mul]
      linarith
    · linarith [mul_lt_mul_of_pos_left h hs]
  exact ⟨hsec 0 (by decide) hx'.1,hsec 1 (by decide) hx'.2⟩

noncomputable def base (R : ℝ) : R3 := R • ev 1

theorem norm_base (hR : 0 < R) : ‖base R‖ = R := by
  rw [base,norm_smul,norm_ev,Real.norm_of_nonneg hR.le,mul_one]

theorem base_mem (hR : 0 < R) : base R ∈ overlap := by
  constructor <;> rw [mem_sector_iff,norm_base hR] <;>
    simp [base,ev] <;> linarith

/-- A common vertex on the third coordinate axis connects the chosen
base point to any point of the overlap by two short chords. -/
theorem two_chords (hR : 0 < R) (hx : ‖x‖ = R) (hx' : x ∈ overlap) :
    ∃ y : R3, ‖y‖ = R ∧
      (∀ z ∈ segment ℝ (base R) y, R/2 ≤ ‖z‖ ∧ z ∈ overlap) ∧
      (∀ z ∈ segment ℝ y x, R/2 ≤ ‖z‖ ∧ z ∈ overlap) := by
  obtain ⟨s,hs,hp⟩ : ∃ s : ℝ, ‖s‖ = R ∧ 0 ≤ s * x 2 := by
    rcases le_total 0 (x 2) with h|h
    · exact ⟨R,Real.norm_of_nonneg hR.le,mul_nonneg hR.le h⟩
    · exact ⟨-R,by rw [norm_neg,Real.norm_of_nonneg hR.le],
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hR.le) h⟩
  let y := s • ev 2
  have hy : ‖y‖ = R := by rw [norm_smul,norm_ev,mul_one,hs]
  have he (i : Fin 3) (hi : i ≠ 2) : y i = 0 := by
    simp [y,ev,hi]
  refine ⟨y,hy,?_,?_⟩
  · intro z hz
    apply segment_orthogonal hR (norm_base hR) hy (base_mem hR) he _ hz
    rw [real_inner_comm,base,real_inner_smul_right,inner_ev_right,he 1 (by decide),mul_zero]
  · intro z hz
    rw [segment_symm] at hz
    apply segment_orthogonal hR hx hy hx' he _ hz
    simpa only [y,real_inner_smul_right,inner_ev_right] using hp

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : R3 → Y} {C : ℝ}

theorem chord_estimate (hR : 0 < R) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hd : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z‖ ≤ ‖f z‖ / (4 * R) + C) :
    ‖f y‖ ≤ 2 * ‖f x‖ + 4 * R * C := by
  have hcomp : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨a,ha,hm⟩ := hcomp.exists_isMaxOn ⟨x,left_mem_segment _ _ _⟩
    (show ContinuousOn (fun z => ‖f z‖) (segment ℝ x y) from fun z hz =>
      (hd z hz).1.continuousAt.norm.continuousWithinAt)
  have hb (z) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ f z‖ ≤ ‖f a‖ / (4 * R) + C := by
    refine (hd z hz).2.trans ?_
    gcongr
    exact hm hz
  have hh := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).1) hb (left_mem_segment _ _ _) ha
  have hB : ‖a‖ ≤ R := mem_closedBall_zero_iff.mp
    ((convex_closedBall (0:R3) R).segment_subset (mem_closedBall_zero_iff.mpr hx.le)
      (mem_closedBall_zero_iff.mpr hy.le) ha)
  have hn : 0 ≤ ‖f a‖ / (4 * R) + C := (norm_nonneg _).trans (hb a ha)
  have ha' : ‖f a - f x‖ ≤ ‖f a‖ / 2 + 2 * R * C := by
    refine hh.trans ?_
    calc
      _ ≤ (‖f a‖ / (4 * R) + C) * (2 * R) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_sub_le a x]) hn
      _ = _ := by field_simp; ring
  apply (show ‖f y‖ ≤ ‖f a‖ from hm (right_mem_segment _ _ _)).trans
  linarith [norm_sub_norm_le (f a) (f x)]

/-- A radial anchor and a first derivative bound give zeroth order
decay throughout the overlap. -/
theorem overlap_growth
    (h₀ : ∀ᶠ r : ℝ in atTop, f (base r) = 0)
    (hC : 0 ≤ C)
    (hd : ∀ᶠ z in (cartesian.onOpen overlap_open).tail,
      DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z‖ ≤ ‖f z‖ / (8 * ‖z‖) + C * ‖z‖^(-(5/2:ℝ))) :
    Growth (cartesian.onOpen overlap_open) (-(3/2)) f := by
  have h : ∀ᶠ z in infinity, z ∈ overlap → DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z‖ ≤ ‖f z‖ / (8 * ‖z‖) + C * ‖z‖^(-(5/2:ℝ)) :=
    eventually_inf_principal.mp hd
  obtain ⟨r,hr,hb⟩ := ADM.eventually_iff.mp h
  refine ⟨12 * C * (1/2:ℝ)^(-(5/2:ℝ)),by positivity,eventually_inf_principal.mpr ?_⟩
  filter_upwards [ADM.eventually_gt (2*r),cartesian.large.eventually h₀] with x hx hx₀
  intro hx'
  let R := ‖x‖
  have hR : 0 < R := by unfold R; linarith
  obtain ⟨y,hy,ha,hb'⟩ := two_chords hR (x:=x) rfl hx'
  let D := C * (R/2)^(-(5/2:ℝ))
  have hbd (z : R3) (hz : R/2 ≤ ‖z‖ ∧ z ∈ overlap) :
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ ‖f z‖ / (4 * R) + D := by
    obtain ⟨hd₁,hd₂⟩ := hb z (by unfold R at hz; linarith [hz.1]) hz.2
    refine ⟨hd₁,hd₂.trans (add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (by linarith [hz.1])) (mul_le_mul_of_nonneg_left ?_ hC))⟩
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hz.1 (by norm_num)
  have h₁ := chord_estimate hR (norm_base hR) hy (fun z hz => hbd z (ha z hz))
  have h₂ := chord_estimate hR hy (x:=y) (y:=x) rfl (fun z hz => hbd z (hb' z hz))
  change f (base R) = 0 at hx₀
  rw [hx₀,norm_zero] at h₁
  change ‖f x‖ ≤ _ * R^(-(3/2:ℝ))
  calc
    _ ≤ 12 * R * D := by linarith
    _ = _ := by
      have hp : R^(-(3/2:ℝ)) = R * R^(-(5/2:ℝ)) := by
        rw [show -(3/2:ℝ) = 1 + -(5/2) by norm_num,Real.rpow_add hR,Real.rpow_one]
      unfold D
      rw [hp,show R/2 = R * (1/2) by ring,Real.mul_rpow hR.le (by norm_num)]
      ring

variable {g : R3 → SpatialForm} {Γ : R3 → Acceleration} {H F G : R3 → SpatialEnd}

theorem derivative_id (Γ : R3 → Acceleration) (H : R3 → SpatialEnd) (x : R3) :
    fderiv ℝ H x = ContinuousLinearMap.mul ℝ SpatialEnd (H x) ∘L Γ x + error Γ id H x := by
  apply ContinuousLinearMap.ext
  intro u
  rw [add_apply,error_apply,fderiv_id]
  change fderiv ℝ H x u = H x * Γ x u + (fderiv ℝ H x u - H x * Γ x u)
  abel

theorem Geometry.control (hg : Geometry g Γ) :
    ∀ᶠ z in infinity, ∀ H : R3 → SpatialEnd,
      ‖fderiv ℝ H z‖ ≤ ‖H z‖ / (8 * ‖z‖) + ‖error Γ id H z‖ := by
  filter_upwards [hg.small.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    ADM.eventually_gt 0] with z hz hz'
  intro H
  rw [derivative_id Γ H z]
  apply (norm_add_le _ _).trans
  refine add_le_add_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) _
  have hm : ‖ContinuousLinearMap.mul ℝ SpatialEnd (H z)‖ ≤ ‖H z‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => norm_mul_le (H z) v)
  apply (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
  rw [le_div_iff₀ (by positivity)]
  have hs : ‖z‖ * ‖Γ z‖ < 1/8 := hz
  nlinarith [mul_le_mul_of_nonneg_left hs.le (norm_nonneg (H z))]

theorem Geometry.overlap_estimate (hg : Geometry g Γ)
    (hs : ∀ᶠ z in (cartesian.onOpen overlap_open).tail, ContDiffAt ℝ ∞ H z)
    (hd : ∀ n, Estimate (cartesian.onOpen overlap_open) n (-(5/2)) (error Γ id H))
    (h₀ : ∀ᶠ r : ℝ in atTop, H (base r) = 0)
    (n : ℕ) : Estimate (cartesian.onOpen overlap_open) n (-(3/2)) H := by
  have hb : Growth (cartesian.onOpen overlap_open) (-(3/2)) H := by
    obtain ⟨C,hC,he⟩ := (hd 0).growth
    apply overlap_growth h₀ hC
    filter_upwards [hs,he,hg.control.filter_mono inf_le_left] with z hz hy h
    exact ⟨hz.differentiableAt (by simp),(h H).trans (add_le_add_right hy _)⟩
  induction n with
  | zero => exact Estimate.zero (hs.mono fun _ hx => hx.of_le (by simp)) hb
  | succ n ih =>
    apply Estimate.succ (hs.mono fun _ hx => hx.differentiableAt (by simp)) hb
    have he := (ih.map (ContinuousLinearMap.mul ℝ SpatialEnd)).clm_comp
      ((hg.connection n).onOpen overlap_open)
    rw [show -(3/2:ℝ) + -1 = -(5/2) by norm_num] at he
    rw [show -(3/2:ℝ) - 1 = -(5/2) by norm_num]
    exact (he.add (hd n)).congr (Eventually.of_forall fun z => (derivative_id Γ H z).symm)

theorem Transported.restrict {U V : Set R3} {hU : IsOpen U} {hV : IsOpen V}
    (h : Transported (cartesian.onOpen hU) g Γ id F) (hs : V ⊆ U) :
    Transported (cartesian.onOpen hV) g Γ id F := by
  have ht : (cartesian.onOpen hV).tail ≤ (cartesian.onOpen hU).tail :=
    inf_le_inf_left _ (principal_mono.mpr hs)
  exact ⟨h.smooth.filter_mono ht,fun n => (h.bound n).restrict ht rfl,h.metric.filter_mono ht,
    fun n => (h.derivative n).restrict ht rfl⟩

theorem Geometry.compare (hg : Geometry g Γ)
    (hf : Transported (cartesian.onOpen (sector_open (ev 0))) g Γ id F)
    (hk : Transported (cartesian.onOpen (sector_open (ev 1))) g Γ id G)
    (he : ∀ᶠ r : ℝ in atTop, F (r • ev 1) = G (r • ev 1))
    (n : ℕ) : Estimate (cartesian.onOpen overlap_open) n (-(3/2)) (fun x => F x - G x) := by
  have hf' := hf.restrict (hV:=overlap_open) inter_subset_left
  have hk' := hk.restrict (hV:=overlap_open) inter_subset_right
  apply hg.overlap_estimate _ _ _ n
  · filter_upwards [hf'.smooth,hk'.smooth] with z hz hz' using hz.sub hz'
  · intro m
    apply ((hf'.derivative m).sub (hk'.derivative m)).congr
    filter_upwards [hf'.smooth,hk'.smooth] with z hz hz'
    apply ContinuousLinearMap.ext
    intro u
    simp only [sub_apply,error_apply,fderiv_fun_sub (hz.differentiableAt (by simp))
      (hz'.differentiableAt (by simp)),sub_mul]
    abel
  · exact he.mono fun _ hy => sub_eq_zero.mpr hy

end Frame

end StationaryEnds.Completion
