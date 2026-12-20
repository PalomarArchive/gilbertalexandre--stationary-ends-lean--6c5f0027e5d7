module

public import StationaryEnds.RiemannianAppendix.BlowdownDiskJacobian
public import StationaryEnds.RiemannianAppendix.HessianRigidity

/-!
# Rigidity of the squared radius in the limiting disks

At differentiability points of the radial vector field, the volume
identity forces equality in the Ricci comparison. The resulting
first-order equation then holds everywhere and implies smoothness.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

open MetricConnection Completion.Coupled.Ernst

structure Rigid (C : MetricConnection g) : Prop where
  smooth : ∀ i, ∀ x ∈ ball 0 4, ContDiffAt ℝ ∞ (D.radius i) x
  unit : ∀ i, ∀ x ∈ ball 0 4, (D.connection C i).gradientSq (D.radius i) x = 1
  homothetic : ∀ i, ∀ x ∈ ball 0 4, Homothety.Equation (D.connection C i) (D.euler C i) x

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {v w : E3 → ℝ} {V r₀ : ℝ}
  {x : E3} {C : MetricConnection g} {i : Fin D.m}

lemma homothetic_at (C : MetricConnection g) (hp : Physical μ Φ g)
    (hS : Tendsto S atTop atTop) (hb : P.Thick μ)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 V))
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x)
    (i : Fin D.m) (hx : x ∈ ball 0 4) (hd : DifferentiableAt ℝ (D.euler C i) x) :
    Homothety.Equation (D.connection C i) (D.euler C i) x := by
  have hh := D.radial C hp hS hb hvol hal hg i hx
  have hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (D.potential i) y := by
    filter_upwards [hh.diff] with y hy
    unfold potential
    fun_prop
  exact (D.endpoint C i).hessian_rigidity hf hd
    (D.ricci_nonnegative C hS he i (ball_subset_ball (by norm_num : (4:ℝ) ≤ 6) hx) _)
    (D.jacobian C hp hS hb hvol hal hg i hx hd)

theorem rigid (C : MetricConnection g) (hp : Physical μ Φ g)
    (hS : Tendsto S atTop atTop) (hb : P.Thick μ)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 V))
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) : D.Rigid C := by
  have hu (i : Fin D.m) (x : E3) (hx : x ∈ ball 0 4) := D.radial C hp hS hb hvol hal hg i hx
  have hh (i : Fin D.m) (x : E3) (hx : x ∈ ball 0 4) :
      ContDiffAt ℝ ∞ (D.potential i) x ∧
      Homothety.Equation (D.connection C i) (D.euler C i) x := by
    obtain ⟨K,hK,k,hk⟩ := (hu i x hx).locally_lipschitz hS
      (ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hx)
    let U := interior K ∩ ball 0 4
    have ho : IsOpen U := isOpen_interior.inter isOpen_ball
    have hx' : x ∈ U := ⟨mem_interior_iff_mem_nhds.mpr hK,hx⟩
    have hm : LipschitzOnWith k (D.euler C i) U :=
      hk.mono (inter_subset_left.trans interior_subset)
    have hf : ∀ y ∈ U, DifferentiableAt ℝ (D.potential i) y := by
      intro y hy
      have h₀ := (hu i y hy.2).diff.self_of_nhds
      unfold potential
      fun_prop
    have h₁ := Homothety.smooth (C:=D.connection C i) ho hm
      (fun _ h => D.homothetic_at C hp hS hb hvol hal hg he i h.2)
    have h₂ := Homothety.potential (C:=D.connection C i) ho hf h₁
    exact ⟨h₂.contDiffAt (ho.mem_nhds hx'),D.homothetic_at C hp hS hb hvol hal hg he i hx
      ((h₁.contDiffAt (ho.mem_nhds hx')).differentiableAt (by simp))⟩
  refine ⟨?_,fun i x hx => (hu i x hx).unit,fun i x hx => (hh i x hx).2⟩
  intro i x hx
  have hn (y : E3) (hy : y ∈ ball 0 4) : 0 < D.radius i y :=
    lt_of_lt_of_le (by norm_num) (D.interior_band hS i
      (ball_subset_closedBall (ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hy))).1
  have h₀ : 2 * D.potential i x ≠ 0 := by unfold potential; have := hn x hx; positivity
  have hs : ContDiffAt ℝ ∞ (fun y => 2 * D.potential i y) x :=
    contDiffAt_const.mul (hh i x hx).1
  apply (hs.sqrt h₀).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [potential,mul_div_cancel₀ _ two_ne_zero,Real.sqrt_sq (hn y hy).le]

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
