module

public import StationaryEnds.RiemannianAppendix.SpinCylinderCoordinates
public import StationaryEnds.RiemannianAppendix.SpinSecant

/-!
# Inward normals of regular torus levels
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


/-- A smooth local defining function for a parametrized boundary torus.
The sublevel is the compact side of the boundary. -/
structure Defining (S : Set E3) (Y : Plane → E3) (f : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 Y
  immersion : ∀ z, Function.Injective (fderiv ℝ Y z)
  fibers : ∀ z w, Y z = Y w ↔ flatTorus.φ z = flatTorus.φ w
  level : ∀ z, f (Y z) = 0
  regular : ∀ z, ContDiffAt ℝ ∞ f (Y z)
  nonzero : ∀ z, fderiv ℝ f (Y z) ≠ 0
  side : ∀ z, ∀ᶠ x in 𝓝 (Y z), x ∈ S ↔ f x ≤ 0

def inward (Y : Plane → E3) (f : E3 → ℝ) (z : Plane) := -Surface.normal f (Y z)

/-- An orthonormal reference with its second axis close enough to the first
coordinate tangent to be transverse to both other primitive directions. -/
structure Reference (Y N Z : Plane → E3) : Prop where
  smooth : ContDiff ℝ 2 Z
  first : Function.Periodic Z (1,0)
  second : Function.Periodic Z (0,1)
  pair : ∀ z, Pair (N z) (Z z)
  positive : ∀ z, 0 < ⟪Z z,fderiv ℝ Y z (1,0)⟫
  vertical : ∀ z, ⟪cross (N z) (Z z),fderiv ℝ Y z (0,1)⟫ ≠ 0
  diagonal : ∀ z, ⟪cross (N z) (Z z),fderiv ℝ Y z (1,1)⟫ ≠ 0

variable {S : Set E3} {Y : Plane → E3} {f : E3 → ℝ}

namespace Defining

variable (h : Defining S Y f)

include h

theorem first : Function.Periodic Y (1,0) := fun z =>
  (h.fibers _ _).mpr (flatTorus.first z)

theorem second : Function.Periodic Y (0,1) := fun z =>
  (h.fibers _ _).mpr (flatTorus.second z)

theorem mem (z : Plane) : Y z ∈ S :=
  (h.side z).self_of_nhds.mpr (h.level z).le

theorem inward_smooth : ContDiff ℝ 2 (inward Y f) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  exact (((Surface.normal_smooth (h.regular z) (h.nonzero z)).of_le
    (by simp : (2:ℕ∞ω) ≤ ∞)).comp z h.smooth.contDiffAt).neg

theorem inward_first : Function.Periodic (inward Y f) (1,0) := by
  intro z
  simp only [inward,h.first z]

theorem inward_second : Function.Periodic (inward Y f) (0,1) := by
  intro z
  simp only [inward,h.second z]

theorem inward_unit (z : Plane) : ‖inward Y f z‖ = 1 := by
  rw [inward,norm_neg,Surface.normal_unit (h.nonzero z)]

theorem tangent (z v : Plane) : fderiv ℝ f (Y z) (fderiv ℝ Y z v) = 0 := by
  have he : f ∘ Y = Function.const Plane (0:ℝ) := funext h.level
  have hd := fderiv_comp z ((h.regular z).differentiableAt (by simp))
    (h.smooth.differentiable (by simp) z)
  rw [he,fderiv_const] at hd
  exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v) hd).symm

theorem orth (z v : Plane) : ⟪inward Y f z,fderiv ℝ Y z v⟫ = 0 := by
  rw [inward,inner_neg_left,Surface.normal_dot,h.tangent,mul_zero,neg_zero]

theorem inward_negative (z : Plane) : 0 < fderiv ℝ f (Y z) (-inward Y f z) := by
  have hi : 0 < ⟪Surface.normal f (Y z),Surface.normal f (Y z)⟫ := by
    rw [real_inner_self_eq_norm_sq,Surface.normal_unit (h.nonzero z)]
    norm_num
  rw [Surface.normal_dot] at hi
  rw [inward,neg_neg]
  exact pos_of_mul_pos_right hi (by positivity)

end Defining

theorem uniform_strip {P : ℝ → Plane → Prop}
    (hp : ∀ z, ∀ᶠ w : ℝ × Plane in 𝓝 (0,z), P w.1 w.2) :
    ∃ d > (0:ℝ), ∀ r ∈ Icc (0:ℝ) d, ∀ z ∈ square, P r z := by
  have hh : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ∈ square, P r z :=
    (show IsCompact square from isCompact_Icc).eventually_forall_of_forall_eventually
      (fun z _ => hp z)
  obtain ⟨d,hd,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  refine ⟨d,hd,fun r hr => h ?_⟩
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
  exact hr.2

theorem pos_increment {g g' : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : ∀ r ∈ Icc (0:ℝ) t, HasDerivAt g (g' r) r ∧ 0 < g' r) : g 0 < g t := by
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope g g' ht
    (fun r hr => (h r hr).1.continuousAt.continuousWithinAt)
    (fun r hr => (h r (Ioo_subset_Icc_self hr)).1)
  have hh := (h r (Ioo_subset_Icc_self hr)).2
  rw [he] at hh
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hh)

set_option maxHeartbeats 500000 in
theorem Defining.exterior (h : Defining S Y f) :
    ∃ d > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) d, ∀ z, Y z - r • inward Y f z ∉ S := by
  let F (r : ℝ) (z : Plane) := Y z + r • (-inward Y f z)
  let P (r : ℝ) (z : Plane) := (F r z ∈ S ↔ f (F r z) ≤ 0) ∧
    DifferentiableAt ℝ f (F r z) ∧ 0 < fderiv ℝ f (F r z) (-inward Y f z)
  have h₀ (z) : F 0 z = Y z := by simp [F]
  have hp (z : Plane) : ∀ᶠ w : ℝ × Plane in 𝓝 (0,z), P w.1 w.2 := by
    have hc := h.inward_smooth.continuous
    have hY := h.smooth.continuous
    have hF : Continuous (fun w : ℝ × Plane => F w.1 w.2) := by
      unfold F
      fun_prop
    have ht : Tendsto (fun w : ℝ × Plane => F w.1 w.2) (𝓝 (0,z)) (𝓝 (Y z)) := by
      simpa only [h₀] using (hF.continuousAt (x := ((0:ℝ),z))).tendsto
    have hd := ((h.regular z).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
    have hi : ContinuousAt (fun w : ℝ × Plane => fderiv ℝ f (F w.1 w.2) (-inward Y f w.2))
        (0,z) := by
      have hh : ContDiffAt ℝ ∞ f (F 0 z) := by rw [h₀]; exact h.regular z
      exact ((hh.continuousAt_fderiv (by simp)).comp
        (f := fun w : ℝ × Plane => F w.1 w.2) (x := ((0:ℝ),z)) hF.continuousAt).clm_apply
        ((hc.neg.continuousAt (x := z)).comp (f := Prod.snd) (x := ((0:ℝ),z)) continuous_snd.continuousAt)
    filter_upwards [ht.eventually (h.side z),ht.eventually hd,hi.eventually
      (lt_mem_nhds (show 0 < fderiv ℝ f (F 0 z) (-inward Y f z) by rw [h₀]; exact h.inward_negative z))] with w hw hw' hw''
    exact ⟨hw,hw'.differentiableAt one_ne_zero,hw''⟩
  obtain ⟨d,hd,hs⟩ := uniform_strip hp
  refine ⟨d,hd,?_⟩
  intro r hr z
  obtain ⟨w,hw,he⟩ := Stokes.Tube.tile_rep z
  have hz : w ∈ square := ⟨⟨hw.1.1,hw.2.1⟩,hw.1.2.le,hw.2.2.le⟩
  have hh : f (F 0 w) < f (F r w) := by
    refine pos_increment (g := fun t => f (F t w))
      (g' := fun t => fderiv ℝ f (F t w) (-inward Y f w)) hr.1 ?_
    intro t ht
    have h' := (hs t ⟨ht.1,ht.2.trans hr.2⟩ w hz).2
    refine ⟨h'.1.hasFDerivAt.comp_hasDerivAt t ?_,h'.2⟩
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (-inward Y f w)).const_add (Y w))
  rw [h₀,h.level] at hh
  have hn : F r w ∉ S := mt (hs r ⟨hr.1.le,hr.2⟩ w hz).1.mp hh.not_ge
  simpa [F,sub_eq_add_neg,inward,(h.fibers _ _).mpr he] using hn

end StationaryEnds.RiemannianAppendix.Cut.Spin
