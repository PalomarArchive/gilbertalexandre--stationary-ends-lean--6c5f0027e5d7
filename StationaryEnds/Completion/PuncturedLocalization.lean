module

public import StationaryEnds.Completion.PuncturedDecay

/-!
# Localized puncture estimates at arbitrary radius

A fixed smooth cutoff reduces the problem to the homogeneous Dirichlet
case. The initial bound on the Laplacian yields local Lipschitz control,
and convergence of the source at square-root rate gives a finite Hölder
extension with two ordinary derivatives.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Punctured

variable {R t p c : ℝ} {u : Scalar} {x : R3}

theorem scale_mem {s : ℝ} (ht : 0 < t) (hr : s*t ≤ R) (hx : x ∈ ball (0:R3) s) :
    t • x ∈ ball (0:R3) R := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.le,mul_comm]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hx) ht) hr

theorem scale_mem_punct {s : ℝ} (ht : 0 < t) (hr : s*t ≤ R) (hx : x ∈ punct s) :
    t • x ∈ punct R :=
  ⟨scale_mem ht hr hx.1,smul_ne_zero ht.ne' hx.2⟩

/-- A compactly supported representative on the normalized punctured ball.
No value at zero is used by the estimates. -/
noncomputable def localize (t : ℝ) (u : Scalar) : Scalar := fun y => cut 0 1 y * u (t • y)

theorem localize_eq (t : ℝ) (u : Scalar) {x : R3} (hx : x ∈ ball (0:R3) (1/2)) :
    localize t u x = u (t • x) := by
  rw [localize, cut_eq_one zero_lt_one (ball_subset_closedBall hx), one_mul]

theorem localize_trace (t : ℝ) (u : Scalar) :
    EqOn (localize t u) (fun _ => 0) (sphere (0:R3) 1) := by
  intro x hx
  have h : x ∉ ball (0:R3) (3/4*1) := by
    rw [mem_ball_zero_iff,mem_sphere_zero_iff_norm.mp hx]
    norm_num
  rw [localize,cut_eq_zero zero_lt_one h,zero_mul]

theorem localize_ddl (ht : 0 < t) (hr : 2*t ≤ R) (hu : Rough R u)
    (l : List (Fin 3)) (hl : l.length ≤ 3) :
    EqOn (ddl l (localize t u)) (fun y => t^l.length * ddl l u (t • y)) (punct (1/2)) := by
  induction l with
  | nil =>
    intro x hx
    simp only [ddl_nil, List.length_nil,pow_zero,one_mul]
    exact localize_eq _ _ hx.1
  | cons i l ih =>
    intro x hx
    simp only [List.length_cons] at hl
    have h0 : ContDiffOn ℝ ((3:ℕ) : WithTop ℕ∞) u (punct R) := by
      simpa only [Nat.cast_ofNat] using hu.regular
    have hf := ddl_regular_on (isOpen_punct _) h0 l (j := 1) (by omega)
    have hx' := scale_mem_punct ht (show (1/2)*t ≤ R by linarith) hx
    have h := (hf.contDiffAt ((isOpen_punct _).mem_nhds hx')).differentiableAt (by simp)
    simp only [ddl_cons,List.length_cons,pow_succ]
    rw [dd_eqOn (isOpen_punct _) (ih (by omega)) i hx,dd_scale h]

theorem localize_lapl (ht : 0 < t) (hr : 2*t ≤ R) (hu : Rough R u) :
    EqOn (lapl (localize t u)) (fun y => t^2 * lapl u (t • y)) (punct (1/2)) := by
  intro x hx
  simp only [lapl,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => localize_ddl ht hr hu [i,i] (by simp) hx)

theorem localize_rough (ht : 0 < t) (hr : 2*t ≤ R) (hu : Rough R u) :
    Rough 2 (localize t u) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine (((contDiff_cut 0 1).of_le
      (by simp : (3:WithTop ℕ∞) ≤ (⊤:ℕ∞))).contDiffOn).mul ?_
    exact hu.regular.comp (contDiff_id.const_smul t).contDiffOn
      (fun _ hx => scale_mem_punct ht hr hx)
  · exact (hu.value.scale ht).on_punct (R := 1/2) (by norm_num)
      (fun _ hx => localize_eq _ _ hx.1)
  · intro i
    exact ((hu.first i).scale ht |>.const_mul (t ^ [i].length)).on_punct (by norm_num : (0:ℝ)<1/2)
      (localize_ddl ht hr hu [i] (by simp))
  · intro i j
    exact ((hu.second i j).scale ht |>.const_mul (t ^ [i,j].length)).on_punct (by norm_num : (0:ℝ)<1/2)
      (localize_ddl ht hr hu [i,j] (by simp))
  · intro i j k
    exact ((hu.third i j k).scale ht |>.const_mul (t ^ [i,j,k].length)).on_punct
      (by norm_num : (0:ℝ)<1/2) (localize_ddl ht hr hu [i,j,k] (by simp))

theorem shell_sub : shell ⊆ punct 2 :=
  fun _ hx => ⟨closedBall_subset_ball (by norm_num) hx.1,hx.2⟩

theorem zero_lipschitz_of_decay (hu : Rough 2 u)
    (ho : EqOn u (fun _ => 0) (sphere (0:R3) 1))
    (hΔ : Decay (-(1/2)) (lapl u)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ shell, ∀ y ∈ shell, |u x - u y| ≤ L * dist x y := by
  have hc := hu.regular.continuousOn.mono shell_sub
  have hf := lapl_regular (isOpen_punct _) hu.regular
  obtain ⟨N,-,hb⟩ := hu.value.bounded_on_shell hc
  obtain ⟨M,hM,hs⟩ := hΔ.shell_bound (hf.continuousOn.mono shell_sub)
  have hu' : ContDiffOn ℝ 2 u (punct 1) :=
    (hu.regular.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).mono
      (fun _ hx => shell_sub (closed_of_punct hx))
  exact ⟨_,sourceCost_nonneg hM,fun _ hx _ hy => zero_trace_lipschitz
    (by norm_num : (1:ℝ)<2) hu' hc ho hb hf hM (fun z hz => hs z (closed_of_punct hz)) hx hy⟩

/-- A direct interior estimate at the missing point. -/
theorem lip_of_lapl_decay (hR : 0 < R) (hu : Rough R u)
    (hΔ : Decay (-(1/2)) (lapl u)) :
    ∃ r L : ℝ, 0 < r ∧ r < R ∧ 0 ≤ L ∧
      ∀ x ∈ punct r, ∀ y ∈ punct r, |u x - u y| ≤ L * dist x y := by
  let t := R/2
  have ht : 0 < t := by unfold t; positivity
  have hr : 2*t ≤ R := by unfold t; linarith
  have h := localize_rough ht hr hu
  have hd : Decay (-(1/2)) (lapl (localize t u)) :=
    ((hΔ.scale ht).const_mul (t^2)).on_punct (by norm_num : (0:ℝ)<1/2) (localize_lapl ht hr hu)
  obtain ⟨L,hL,hLip⟩ := zero_lipschitz_of_decay h (localize_trace _ _) hd
  have hs (x : R3) (hx : x ∈ punct (t/2)) : t⁻¹ • x ∈ punct (1/2) :=
    scale_mem_punct (inv_pos.mpr ht) (show t/2*t⁻¹ ≤ 1/2 by field_simp; exact le_rfl) hx
  have hs' (x : R3) (hx : x ∈ punct (t/2)) : t⁻¹ • x ∈ shell :=
    ⟨ball_subset_closedBall (ball_subset_ball (by norm_num) (hs x hx).1),(hs x hx).2⟩
  refine ⟨t/2,L*t⁻¹,by positivity,by linarith,by positivity,?_⟩
  intro x hx y hy
  have h0 := hLip _ (hs' x hx) _ (hs' y hy)
  rw [localize_eq _ _ (hs _ hx).1, localize_eq _ _ (hs _ hy).1,
    smul_inv_smul₀ ht.ne', smul_inv_smul₀ ht.ne', dist_eq_norm, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, ← mul_assoc] at h0
  rwa [dist_eq_norm]

theorem zero_completion_of_decay (hu : Rough 2 u)
    (ho : EqOn u (fun _ => 0) (sphere (0:R3) 1))
    (hΔ : Decay (1/2) (fun x => lapl u x - c)) :
    ∃ w : Scalar, EqOn u w (punct 1) ∧ ContDiffOn ℝ 2 w B ∧
      cjNorm (1/7) 2 B w ≠ ⊤ ∧ lapl w 0 = c := by
  have hc := hu.regular.continuousOn.mono shell_sub
  have hf := lapl_regular (isOpen_punct _) hu.regular
  obtain ⟨N,-,hb⟩ := hu.value.bounded_on_shell hc
  obtain ⟨A,hA,hv⟩ := hΔ.shell_bound
    ((hf.continuousOn.mono shell_sub).sub continuousOn_const)
  obtain ⟨D,hD,hd⟩ := (hu.grad_lapl (by norm_num)).shell_bound
    ((hf.continuousOn_fderiv_of_isOpen (isOpen_punct _) le_rfl).norm.mono shell_sub)
  have ht : punct 1 ⊆ punct (2:ℝ) (E := R3) := fun _ hx => shell_sub (closed_of_punct hx)
  have hu' : ContDiffOn ℝ 2 u (punct 1) :=
    (hu.regular.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).mono ht
  refine zero_trace_completion (c := c) hu' hc ho hb
    ((hf.differentiableOn one_ne_zero).mono ht) (add_nonneg hA hD) ?_ ?_
  · intro x hx
    rw [Real.sqrt_eq_rpow]
    exact (hv x (closed_of_punct hx)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
  · intro x hx
    have h0 := (mem_punct.mp hx).1
    have hh := hd x (closed_of_punct hx)
    rw [abs_of_nonneg (norm_nonneg _), Real.rpow_neg (norm_nonneg _),
      show ‖x‖^(3:ℝ) = ‖x‖^3 by norm_cast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)] at hh
    exact hh.trans (le_add_of_nonneg_left hA)

theorem localized_completion (hR : 0 < R) (hu : Rough R u)
    (hΔ : Decay (1/2) (fun x => lapl u x - c)) :
    ∃ t : ℝ, 0 < t ∧ t < R ∧ ∃ w : Scalar, EqOn (fun x => u (t • x)) w (punct (1/2)) ∧
      ContDiffOn ℝ 2 w B ∧ cjNorm (1/7) 2 B w ≠ ⊤ ∧ lapl w 0 = t^2*c := by
  let t := R/2
  have ht : 0 < t := by unfold t; positivity
  have hr : 2*t ≤ R := by unfold t; linarith
  have hd : Decay (1/2) (fun x => lapl (localize t u) x - t^2*c) := by
    refine ((hΔ.scale ht).const_mul (t^2)).on_punct (by norm_num : (0:ℝ)<1/2) ?_
    intro x hx
    simp only [localize_lapl ht hr hu hx, mul_sub]
  obtain ⟨w,hw,hc,hn,h0⟩ := zero_completion_of_decay
    (localize_rough ht hr hu) (localize_trace _ _) hd
  refine ⟨t,ht,by linarith,w,?_,hc,hn,h0⟩
  intro x hx
  have hx' : x ∈ punct 1 := ⟨ball_subset_ball (by norm_num) hx.1,hx.2⟩
  exact (localize_eq _ _ hx.1).symm.trans (hw hx')

theorem unscale_finite {μ : ℝ} {w : Scalar} (ht : 0 < t)
    (hw : ContDiffOn ℝ 2 w B) (hn : cjNorm μ 2 B w ≠ ⊤) :
    ContDiffOn ℝ 2 (fun x => w (t⁻¹ • x)) (ball 0 (t/2)) ∧
      cjNorm μ 2 (ball 0 (t/2)) (fun x => w (t⁻¹ • x)) ≠ ⊤ := by
  have h1 : t/2*t⁻¹ ≤ 1 := by field_simp; linarith
  have hs {x : R3} (hx : x ∈ ball (0:R3) (t/2)) : t⁻¹ • x ∈ B :=
    scale_mem (inv_pos.mpr ht) h1 hx
  refine ⟨hw.comp (contDiff_id.const_smul t⁻¹).contDiffOn (fun _ hx => hs hx), ?_⟩
  have hd (l : List (Fin 3)) (hl : l.length ≤ 2) :
      EqOn (ddl l (fun x => w (t⁻¹ • x)))
        (fun x => t⁻¹^l.length * ddl l w (t⁻¹ • x)) (ball 0 (t/2)) := by
    induction l with
    | nil => intro x _; simp
    | cons i l ih =>
      intro x hx
      rw [List.length_cons] at hl
      have h := diff_ddl_two isOpen_ball hw (hs hx) (l := l) (by omega)
      simp only [ddl_cons,List.length_cons,pow_succ]
      rw [dd_eqOn isOpen_ball (ih (by omega)) i hx,dd_scale h]
  let A := (cjNorm μ 2 B w).toReal
  let K := (max t⁻¹ 1)^2
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  have hbound (l : List (Fin 3)) (hl : l.length ≤ 2) :
      c0N μ B (ddl l w) ≤ ENNReal.ofReal A :=
    (c0N_le_cjNorm hl).trans_eq (ENNReal.ofReal_toReal hn).symm
  have hc (l : List (Fin 3)) (hl : l.length ≤ 2) :
      c0N μ (ball 0 (t/2)) (fun x => ddl l w (t⁻¹ • x)) ≤ ENNReal.ofReal (A+A*t⁻¹^μ) := by
    rw [ENNReal.ofReal_add ha (by positivity)]
    refine add_le_add (supN_le_ofReal fun x hx =>
      abs_le_of_supN_le (hs hx) ha (supN_le_c0N.trans (hbound l hl)))
      (holN_le_of_holder ?_)
    intro x hx y hy
    have h := holder_of_holN_le ha (holN_le_c0N.trans (hbound l hl)) _ (hs hx) _ (hs hy)
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,
      Real.mul_rpow (inv_pos.mpr ht).le (norm_nonneg _),← mul_assoc] at h
    rwa [dist_eq_norm]
  refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal K * ENNReal.ofReal (A+A*t⁻¹^μ))
    (cjNorm_le ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  intro l hl
  rw [c0N_congr (hd l hl),c0N_const_mul]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hc l hl)
  rw [abs_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (inv_pos.mpr ht).le (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) hl)

theorem completion_of_decay (hR : 0 < R) (hu : Rough R u)
    (hΔ : Decay (1/2) (fun x => lapl u x - c)) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ w : Scalar, EqOn u w (punct r) ∧
      ContDiffOn ℝ 2 w (ball 0 r) ∧ cjNorm (1/7) 2 (ball 0 r) w ≠ ⊤ := by
  obtain ⟨t,ht,htr,w,he,hc,hn,-⟩ := localized_completion hR hu hΔ
  refine ⟨t/2,by positivity,by linarith,_,?_,unscale_finite ht hc hn⟩
  intro x hx
  have hx' := scale_mem_punct (inv_pos.mpr ht)
    (show t/2*t⁻¹ ≤ 1/2 by field_simp; exact le_rfl) hx
  simpa only [smul_inv_smul₀ ht.ne'] using he hx'

end Punctured

end StationaryEnds.Completion.Coupled
