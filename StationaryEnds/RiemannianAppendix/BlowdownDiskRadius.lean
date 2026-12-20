module

public import StationaryEnds.RiemannianAppendix.BlowdownNormalLimits
public import StationaryEnds.RiemannianAppendix.BlowdownDiskRicci
public import StationaryEnds.RiemannianAppendix.LocalEikonal

/-!
# The limiting radius is a differentiable distance function

The radial function is differentiable with a locally Lipschitz gradient.
A pair which realizes the radial inequality lies on the geodesic of
that gradient. The resulting local formula includes the starting point.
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

open MetricConnection

def potential (i : Fin D.m) (x : E3) := D.radius i x ^ 2 / 2

def euler (C : MetricConnection g) (i : Fin D.m) :=
  (D.connection C i).gradient (D.potential i)

def shift (C : MetricConnection g) (i : Fin D.m) (t : ℝ) (x : E3) :=
  (D.endpoint C i).point (x,t • D.euler C i x)

lemma shift_zero (C : MetricConnection g) (i : Fin D.m) (x : E3) :
    D.shift C i 0 x = x := by rw [shift,zero_smul,Endpoint.point_zero]

structure Radial (C : MetricConnection g) (i : Fin D.m) (x : E3) : Prop where
  diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (D.radius i) y
  unit : (D.connection C i).gradientSq (D.radius i) x = 1
  lipschitz : ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K ((D.connection C i).gradient (D.radius i)) U
  calibrated : ∀ᶠ p in 𝓝 (x,x), |D.radius i p.2 - D.radius i p.1| = D.sep i p.1 p.2 →
    p.2 = (D.endpoint C i).point (p.1,(D.radius i p.2 - D.radius i p.1) •
      (D.connection C i).gradient (D.radius i) p.1)

variable {i : Fin D.m} {C : MetricConnection g} {x : E3}

theorem radial [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {r₀ v : ℝ}
    (C : MetricConnection g) (hp : Physical μ Φ g)
    (hS : Tendsto S atTop atTop) (hb : P.Thick μ)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (i : Fin D.m) (hx : x ∈ ball 0 4) : D.Radial C i x := by
  obtain ⟨L,hl,hL⟩ := (D.endpoint C i).exists_local_log x
  have hh := D.normal_distance C hp hg hS i hx hl hL
  have hu := D.both_steps hS hb hvol hal hg i
    (ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hx)
  obtain ⟨hd,hv,hc⟩ := (D.endpoint C i).eikonal hl hh hu
  exact ⟨hd.mono fun _ h => h.1,hd.self_of_nhds.2,hv,hc⟩

variable {D}

lemma euler_eq (C : MetricConnection g)
    (hd : DifferentiableAt ℝ (D.radius i) x) :
    D.euler C i x = D.radius i x • (D.connection C i).gradient (D.radius i) x := by
  have hh := ((hd.hasFDerivAt.pow 2).const_smul (2:ℝ)⁻¹).fderiv
  have he : D.potential i = (2:ℝ)⁻¹ • (fun y => D.radius i y^2) :=
    funext fun y => by simp [potential,div_eq_mul_inv,mul_comm]
  symm
  apply (D.connection C i).gradient_unique
  intro v
  rw [map_smul,smul_apply,MetricConnection.gradient_pair,he,hh]
  norm_num [smul_apply]
  ring

lemma Radial.realize (h : D.Radial C i x) :
    ∀ᶠ p in 𝓝 (x,x), ∀ t : ℝ, D.radius i p.2 = (1+t)*D.radius i p.1 →
      D.sep i p.1 p.2 = |D.radius i p.2 - D.radius i p.1| → p.2 = D.shift C i t p.1 := by
  filter_upwards [h.calibrated,continuousAt_fst.eventually h.diff] with p hp hd t ht he
  rw [hp he.symm]
  rw [shift,euler_eq C hd,smul_smul,ht,show (1+t)*D.radius i p.1 - D.radius i p.1 =
    t*D.radius i p.1 by ring]

lemma Radial.locally_lipschitz (h : D.Radial C i x) (hS : Tendsto S atTop atTop)
    (hx : x ∈ ball 0 8) :
    ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K (D.euler C i) U := by
  obtain ⟨V,hV,k,hk⟩ := h.lipschitz
  let F := fun y => (D.radius i y,(D.connection C i).gradient (D.radius i) y)
  have hh : LipschitzOnWith ⟨2*D.a,by linarith [D.pos]⟩ (D.radius i) (ball 0 8) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [Real.dist_eq]
    exact (D.radius_le_sep hS i _ _).trans
      (D.upper i y (ball_subset_closedBall hy) z (ball_subset_closedBall hz))
  have ht := hh.mono (inter_subset_left (t:=V))
  have hf := ht.prodMk (hk.mono inter_subset_right)
  have hc : ContinuousAt F x := hf.continuousOn.continuousAt (inter_mem
    (isOpen_ball.mem_nhds hx) hV)
  have hj : ContDiffAt ℝ 1 (fun z : ℝ × E3 => z.1 • z.2) (F x) := by fun_prop
  obtain ⟨l,W,hW,hw⟩ := hj.exists_lipschitzOnWith
  let U := (ball 0 8 ∩ V) ∩ (F ⁻¹' W ∩ {y | DifferentiableAt ℝ (D.radius i) y})
  have hu : U ∈ 𝓝 x := inter_mem (inter_mem (isOpen_ball.mem_nhds hx) hV)
    (inter_mem (hc.preimage_mem_nhds hW) h.diff)
  have he : MapsTo F U W := fun _ hy => hy.2.1
  have hl := hw.comp (hf.mono inter_subset_left) he
  refine ⟨U,hu,l * max ⟨2*D.a,by linarith [D.pos]⟩ k,?_⟩
  intro y hy z hz
  rw [euler_eq C hy.2.2,euler_eq C hz.2.2]
  exact hl hy hz

lemma shift_derivative (hd : DifferentiableAt ℝ (D.euler C i) x) (t : ℝ) :
    HasFDerivAt (D.shift C i t) ((fderiv ℝ (D.endpoint C i).point
      (x,t • D.euler C i x)).comp ((ContinuousLinearMap.id ℝ E3).prod
        (t • fderiv ℝ (D.euler C i) x))) x :=
  ((D.endpoint C i).smooth.differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hd.hasFDerivAt.const_smul t))

lemma shift_invertible (hd : DifferentiableAt ℝ (D.euler C i) x) :
    ∀ᶠ t in 𝓝 (0:ℝ), (fderiv ℝ (D.shift C i t) x).IsInvertible := by
  have h₀ : (fderiv ℝ (D.shift C i 0) x).IsInvertible := by
    rw [show D.shift C i 0 = id from funext (D.shift_zero C i),fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ E3,rfl⟩
  have hc : Continuous (fun t => fderiv ℝ (D.shift C i t) x) := by
    simp_rw [(shift_derivative hd _).fderiv]
    have hh := (D.endpoint C i).smooth.continuous_fderiv (by simp)
    have he (t : ℝ) :
        (ContinuousLinearMap.id ℝ E3).prod (t • fderiv ℝ (D.euler C i) x) =
        (ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] E3) +
          t • (0 : E3 →L[ℝ] E3).prod (fderiv ℝ (D.euler C i) x) := by
      ext z <;> simp [ContinuousLinearMap.prod_apply]
    simp_rw [he]
    exact (hh.comp (show Continuous (fun t : ℝ => (x,t • D.euler C i x)) by fun_prop)).clm_comp
      (continuous_const.add (continuous_id.smul continuous_const))
  exact hc.continuousAt.eventually h₀.eventually_nhds

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
