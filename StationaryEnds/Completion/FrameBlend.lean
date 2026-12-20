module

public import StationaryEnds.Completion.FrameOverlap

/-!
# Blending two transported coframes

A scale-invariant cutoff is supported on the common angular region.
The resulting smooth field differs from each local coframe by a term
of order −3/2 on its entire sector.
-/

@[expose] public section

namespace StationaryEnds.Completion

open MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff

set_option maxSynthPendingDepth 6


namespace Frame

open Elliptic
open scoped RealInnerProductSpace

variable {F G H : R3 → SpatialEnd} {g : R3 → SpatialForm} {Γ : R3 → Acceleration}
  {S T U : Scale R3}

/-- Closeness to a local parallel frame on the indicated sector. -/
structure Close (S : Scale R3) (H F : R3 → SpatialEnd) : Prop where
  smooth : ∀ᶠ x in S.tail, ContDiffAt ℝ ∞ H x
  rate : ∀ n, Estimate S n (-(3/2)) (fun x => H x - F x)

theorem Close.cover (hs : Close S H F) (ht : Close T H F)
    (hu : U.tail ≤ S.tail ⊔ T.tail) (hr : S.radius = U.radius) (hr' : T.radius = U.radius) :
    Close U H F :=
  ⟨(eventually_sup.mpr ⟨hs.smooth,ht.smooth⟩).filter_mono hu,
    fun n => (hs.rate n).cover (ht.rate n) hu hr hr'⟩

theorem Close.of_eq (hs : ∀ᶠ x in S.tail, ContDiffAt ℝ ∞ F x) (he : H =ᶠ[S.tail] F) :
    Close S H F := by
  refine ⟨?_,fun n => (Estimate.zero_fun _ _ _).congr ?_⟩
  · filter_upwards [hs,S.localize he] with x hx h
    exact hx.congr_of_eventuallyEq h
  · filter_upwards [he] with x hx using (sub_eq_zero.mpr hx).symm

theorem cover_filter {A B C : Set R3} {ha : IsOpen A} {hb : IsOpen B} {hc : IsOpen C}
    (h : A ⊆ B ∪ C) :
    (cartesian.onOpen ha).tail ≤ (cartesian.onOpen hb).tail ⊔ (cartesian.onOpen hc).tail := by
  change infinity ⊓ 𝓟 A ≤ infinity ⊓ 𝓟 B ⊔ infinity ⊓ 𝓟 C
  rw [← inf_sup_left,sup_principal]
  exact inf_le_inf_left _ (principal_mono.mpr h)

theorem cover_sectors :
    infinity ≤ (cartesian.onOpen (sector_open (ev 0))).tail ⊔
      (cartesian.onOpen (sector_open (ev 1))).tail := by
  change infinity ≤ infinity ⊓ 𝓟 (sector (ev 0)) ⊔ infinity ⊓ 𝓟 (sector (ev 1))
  rw [← inf_sup_left,sup_principal]
  exact le_inf le_rfl (le_principal_iff.mpr ((ADM.eventually_gt 0).mono fun _ hx => sector_cover hx))

noncomputable def coefficient (x : R3) : ℝ :=
  Real.smoothTransition (10 * (x 0 / ‖x‖) + 8)

theorem coefficient_smooth : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ coefficient x := by
  filter_upwards [ADM.eventually_gt 0] with x hx
  exact Real.smoothTransition.contDiffAt.comp x
    ((contDiffAt_const.mul (((cproj 0).contDiff.contDiffAt).div
      (contDiffAt_id.norm ℝ (norm_pos_iff.mp hx)) hx.ne')).add contDiffAt_const)

theorem coefficient_estimate (n : ℕ) : Estimate cartesian n 0 coefficient := by
  have he := (radius_estimates n).2.smul ((Estimate.cartesian_id n).map (cproj 0))
  rw [neg_add_cancel] at he
  let φ := fun t : ℝ => Real.smoothTransition (10 * t + 8)
  have hs : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)
  apply (he.comp_bounded hs).congr
  filter_upwards with x
  change φ (‖x‖⁻¹ * x 0) = φ (x 0 / ‖x‖)
  rw [div_eq_mul_inv,mul_comm]

noncomputable def blend (F G : R3 → SpatialEnd) (x : R3) : SpatialEnd :=
  G x + coefficient x • (F x - G x)

theorem blend_sub (F G : R3 → SpatialEnd) (x : R3) :
    blend F G x - F x = (coefficient x - 1) • (F x - G x) := by
  rw [blend,sub_smul,one_smul]
  abel

noncomputable def firstCore : Set R3 := {x | -(7/10:ℝ) * ‖x‖ < x 0}

noncomputable def secondCore : Set R3 := {x | x 0 < -(4/5:ℝ) * ‖x‖}

theorem firstCore_open : IsOpen firstCore :=
  isOpen_lt (continuous_const.mul continuous_norm) (cproj 0).continuous

theorem secondCore_open : IsOpen secondCore :=
  isOpen_lt (cproj 0).continuous (continuous_const.mul continuous_norm)

theorem first_cover : sector (ev 0) ⊆ firstCore ∪ overlap := by
  intro x hx
  by_cases hh : x ∈ firstCore
  · exact Or.inl hh
  right
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr fun h => by
    subst x
    simp [mem_sector_iff] at hx
  exact ⟨hx,second_of_first hp (le_of_not_gt hh)⟩

theorem second_cover : sector (ev 1) ⊆ secondCore ∪ overlap := by
  intro x hx
  by_cases hh : x ∈ secondCore
  · exact Or.inl hh
  right
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr fun h => by
    subst x
    simp [mem_sector_iff] at hx
  refine ⟨(mem_sector_iff _ _).mpr ?_,hx⟩
  change ¬ x 0 < -(4/5:ℝ) * ‖x‖ at hh
  linarith

theorem blend_first :
    blend F G =ᶠ[(cartesian.onOpen firstCore_open).tail] F := by
  apply eventually_inf_principal.mpr
  filter_upwards [ADM.eventually_gt 0] with x hx
  intro hh
  change -(7/10:ℝ) * ‖x‖ < x 0 at hh
  have hp : -(7/10:ℝ) ≤ x 0 / ‖x‖ := (le_div_iff₀ hx).mpr hh.le
  rw [blend,coefficient,Real.smoothTransition.one_of_one_le (by linarith),one_smul]
  abel

theorem blend_second :
    blend F G =ᶠ[(cartesian.onOpen secondCore_open).tail] G := by
  apply eventually_inf_principal.mpr
  filter_upwards [ADM.eventually_gt 0] with x hx
  intro hh
  change x 0 < -(4/5:ℝ) * ‖x‖ at hh
  have hp : x 0 / ‖x‖ ≤ -(4/5:ℝ) := (div_le_iff₀ hx).mpr hh.le
  rw [blend,coefficient,Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul,add_zero]

theorem first_sub : firstCore ⊆ sector (ev 0) := by
  intro x hx
  rw [mem_sector_iff]
  change -(7/10:ℝ) * ‖x‖ < x 0 at hx
  linarith [norm_nonneg x]

theorem second_sub : secondCore ⊆ sector (ev 1) := by
  intro x hx
  change x 0 < -(4/5:ℝ) * ‖x‖ at hx
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr fun h => by subst x; simp at hx
  exact second_of_first hp (by linarith)

theorem Geometry.blend_close (hg : Geometry g Γ)
    (hf : Transported (cartesian.onOpen (sector_open (ev 0))) g Γ id F)
    (hk : Transported (cartesian.onOpen (sector_open (ev 1))) g Γ id G)
    (he : ∀ᶠ r : ℝ in atTop, F (r • ev 1) = G (r • ev 1)) :
    Close (cartesian.onOpen (sector_open (ev 0))) (blend F G) F ∧
      Close (cartesian.onOpen (sector_open (ev 1))) (blend F G) G := by
  have hf' := hf.restrict (hV:=overlap_open) inter_subset_left
  have hk' := hk.restrict (hV:=overlap_open) inter_subset_right
  have hs : ∀ᶠ x in (cartesian.onOpen overlap_open).tail, ContDiffAt ℝ ∞ (blend F G) x := by
    filter_upwards [hf'.smooth,hk'.smooth,coefficient_smooth.filter_mono inf_le_left] with x hi hj h
    exact hj.add (h.smul (hi.sub hj))
  have hd := hg.compare hf hk he
  constructor
  · have hu := Close.of_eq (hf.restrict (hV:=firstCore_open) first_sub).smooth (blend_first (G:=G))
    refine hu.cover ⟨hs,?_⟩ (cover_filter first_cover) rfl rfl
    intro n
    have hw := (((coefficient_estimate n).sub (Estimate.const _ _ (1:ℝ))).onOpen overlap_open).smul (hd n)
    rw [zero_add] at hw
    exact hw.congr (Eventually.of_forall fun x => (blend_sub F G x).symm)
  · have hu := Close.of_eq (hk.restrict (hV:=secondCore_open) second_sub).smooth
      (blend_second (F:=F))
    refine hu.cover ⟨hs,?_⟩ (cover_filter second_cover) rfl rfl
    intro n
    have hw := ((coefficient_estimate n).onOpen overlap_open).smul (hd n)
    rw [zero_add] at hw
    exact hw.congr (Eventually.of_forall fun x => (add_sub_cancel_left _ _).symm)

end Frame

end StationaryEnds.Completion
