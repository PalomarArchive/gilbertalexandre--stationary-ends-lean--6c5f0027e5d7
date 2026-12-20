module

public import StationaryEnds.RiemannianAppendix.SpinFold

/-!
# A uniform neighborhood of the diagonal

The normal, a transverse field and the moving tangent stay
independent in a uniform angular interval. Rolle’s theorem then
separates all sufficiently short chords from the transverse line.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

variable {γ ν M : ℝ → E3}

def independent (γ ν M : ℝ → E3) :=
  ∀ s, ⟪cross (ν s) (M s),deriv γ s⟫ ≠ 0

lemma deriv_periodic (hγ : Differentiable ℝ γ) (hp : Function.Periodic γ 1) :
    Function.Periodic (deriv γ) 1 := by
  intro s
  change fderiv ℝ γ (s+1) 1 = fderiv ℝ γ s 1
  rw [periodic_derivative hp (hγ _)]

theorem uniform_independent (hγ : ContDiff ℝ 1 γ) (hν : Continuous ν) (hM : Continuous M)
    (hp : Function.Periodic γ 1) (hq : Function.Periodic ν 1) (hr : Function.Periodic M 1)
    (ht : independent γ ν M) :
    ∃ a > (0:ℝ), ∀ s t u : ℝ, |t| ≤ a → |u| ≤ a →
      ⟪cross (ν (s-t/2)) (M s),deriv γ (s+u)⟫ ≠ 0 := by
  let D := fun (p : Plane × ℝ) =>
    ⟪cross (ν (p.2 - p.1.1/2)) (M p.2),deriv γ (p.2 + p.1.2)⟫
  have hd := hγ.continuous_deriv le_rfl
  have hc : Continuous D := by
    unfold D
    simp_rw [cross_eq]
    exact Continuous.inner (by fun_prop) (by fun_prop)
  have hh : ∀ᶠ v in 𝓝 ((0,0):Plane), ∀ s ∈ Icc (0:ℝ) 1, D (v,s) ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    exact hc.continuousAt.eventually_ne (by simpa [D] using ht s)
  obtain ⟨a,ha,hA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  refine ⟨a,ha,?_⟩
  intro s t u h₁ h₂
  have hv : (t,u) ∈ closedBall ((0,0):Plane) a := by
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    exact max_le h₁ h₂

  have hi := hA hv (Int.fract s) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  change ⟪cross (ν (Int.fract s-t/2)) (M (Int.fract s)),deriv γ (Int.fract s+u)⟫ ≠ 0 at hi
  have h₃ := deriv_periodic (hγ.differentiable one_ne_zero) hp
  rw [show Int.fract s-t/2 = s-t/2 - (⌊s⌋:ℝ) * 1 by unfold Int.fract; ring,
    show Int.fract s+u = s+u - (⌊s⌋:ℝ) * 1 by unfold Int.fract; ring,
    show Int.fract s = s - (⌊s⌋:ℝ) * 1 by unfold Int.fract; ring,
    hq.sub_int_mul_eq,hr.sub_int_mul_eq,h₃.sub_int_mul_eq] at hi
  exact hi

lemma nonzero_increment {x y a b : ℝ} {v : E3} (hγ : Differentiable ℝ γ)
    (hxy : x ≠ y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (ht : ∀ z ∈ Icc a b, ⟪v,deriv γ z⟫ ≠ 0) :
    ⟪v,γ x - γ y⟫ ≠ 0 := by
  let f := fun z => ⟪v,γ z⟫
  have hc : Continuous f := continuous_const.inner hγ.continuous
  have hh (z) : deriv f z = ⟪v,deriv γ z⟫ := by
    simpa only [inner_zero_left,add_zero] using
      ((hasDerivAt_const z v).inner ℝ (hγ z).hasDerivAt).deriv
  rw [inner_sub_right,Ne,sub_eq_zero]
  intro he
  rcases lt_or_gt_of_ne hxy with h|h
  · obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero (f := f) h hc.continuousOn he
    exact ht z ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩ ((hh z).symm.trans hz')
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero (f := f) h hc.continuousOn he.symm
  exact ht z ⟨hy.1.trans hz.1.le,hz.2.le.trans hx.2⟩ ((hh z).symm.trans hz')

lemma avoid_project {u v d : E3} (r : ℝ) (h : ⟪cross u v,d⟫ ≠ 0) :
    projectOut (normal (d+r • u)) v ≠ 0 := by
  apply projectOut_nonzero (w := cross u (d+r • u))
  · rw [normal,real_inner_smul_right,cross_dot_right,mul_zero]
  rw [cross_dot,triple_cycle,triple_flip _ v,← triple_cycle u,← cross_dot,
    inner_add_right,real_inner_smul_right,cross_dot_left,mul_zero,add_zero]
  exact neg_ne_zero.mpr h

def chordDirection (γ ν : ℝ → E3) (D : ℝ → ℝ) (z : Plane) :=
  normal (γ (z.1+z.2/2) - γ (z.1-z.2/2) + D z.2 • ν (z.1-z.2/2))

lemma chord_center (D : ℝ → ℝ) (hd : 0 < D 0) (hu : ∀ s, ‖ν s‖ = 1) (s : ℝ) :
    chordDirection γ ν D (s,0) = ν s := by
  simp [chordDirection,normal,norm_smul,hu,Real.norm_of_nonneg hd.le,smul_smul,hd.ne']

theorem chord_band (hγ : ContDiff ℝ 1 γ) (hν : Continuous ν) (hM : Continuous M)
    (hp : Function.Periodic γ 1) (hq : Function.Periodic ν 1) (hr : Function.Periodic M 1)
    (ht : independent γ ν M) (ho : ∀ s, Pair (ν s) (M s)) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/4 ∧ ∀ D : ℝ → ℝ, 0 < D 0 →
      ∀ z ∈ band (-a) a, projectOut (chordDirection γ ν D z) (M z.1) ≠ 0 := by
  obtain ⟨a,ha,hA⟩ := uniform_independent hγ hν hM hp hq hr ht
  refine ⟨min a (1/4),lt_min ha (by norm_num),min_le_right _ _,?_⟩
  intro D hD z hz
  obtain ⟨s,t⟩ := z
  by_cases h : t = 0
  · subst t
    rw [chord_center D hD (fun s => (ho s).norm₁)]
    exact (ho s).project_ne (by simp)
  have hu : |t| ≤ a := (abs_le.mpr hz).trans (min_le_left _ _)
  have hb := abs_le.mp hu
  change projectOut (normal (γ (s+t/2) - γ (s-t/2) + D t • ν (s-t/2))) (M s) ≠ 0
  apply avoid_project _ (nonzero_increment (a := s-a) (b := s+a)
    (hγ.differentiable one_ne_zero) (by exact fun h' => h (by linarith))
    (by constructor <;> linarith) (by constructor <;> linarith) ?_)
  intro u hU
  have he := hA s t (u-s) hu (abs_le.mpr (by rw [mem_Icc] at hU; constructor <;> linarith))
  rw [show s+(u-s) = u by ring] at he
  exact he

end Spin

end StationaryEnds.RiemannianAppendix.Cut
