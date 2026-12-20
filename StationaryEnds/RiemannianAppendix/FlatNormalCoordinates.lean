module

public import StationaryEnds.RiemannianAppendix.BlowdownApproximation
public import StationaryEnds.RiemannianAppendix.GeodesicDeviation
public import StationaryEnds.RiemannianAppendix.ParallelFrame

/-!
# Flat normal coordinates adapted to a radial potential

In a flat neighborhood the derivative of the exponential is parallel
along every ray. If the covariant derivative of a vector field is the
identity, its norm in these coordinates is distance to a fixed point.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open MetricConnection

namespace FlatNormal

variable {g : E3 → Bil3} {C : MetricConnection g} {x u : E3}
    {V : E3 → E3} {ρ : E3 → ℝ}

abbrev Exp (C : MetricConnection g) (x : E3) := C.Exponential (Homeomorph.refl E3) x

def exponential (E : C.Endpoint) (B : Frame) (hB : OrthonormalAt (g x) B) : Exp C x where
  F := E.exp x B
  smooth := E.smooth_exp x B
  base := E.exp_zero x B
  ortho := by rw [E.exp_zero,E.derivative_exp]; exact hB
  equation := E.equation x B

variable (A : Exp C x)

lemma parallel_angular (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ a b c,
    C.curvature (A.ray u t) a b c = 0) (v : E3) :
    C.Parallel (A.ray u) (A.vel u) 1 (A.angularD u v) := by
  intro t ht
  simpa only [h t ht,neg_zero,zero_sub] using (A.jacobi u v).second t

lemma angular_eq (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ a b c,
    C.curvature (A.ray u t) a b c = 0) (v : E3) :
    fderiv ℝ A.F u v = A.angularD u v 1 := by
  let Y := fun t : ℝ => A.angular u v t - t • A.angularD u v t
  have hp : C.Parallel (A.ray u) (A.vel u) 1 Y := by
    intro t ht
    refine (((A.jacobi u v).first t).sub ((hasDerivAt_id' t).smul
      (parallel_angular A h v t ht))).congr_deriv ?_
    simp only [Y,one_smul,map_sub,map_smul,smul_neg]
    abel
  have hz : C.Parallel (A.ray u) (A.vel u) 1 (fun _ => 0) := by
    intro t _
    simpa using hasDerivAt_const t (0:E3)
  have he := hp.uniq hz (A.geodesic u 0 1) (by simp [Y,A.angular_zero])
    (right_mem_Icc.mpr zero_le_one)
  simpa [Y,Exponential.angular,sub_eq_zero] using he

lemma isometry (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ a b c,
    C.curvature (A.ray u t) a b c = 0) (v w : E3) :
    g (A.F u) (fderiv ℝ A.F u v) (fderiv ℝ A.F u w) = ⟪v,w⟫ := by
  rw [angular_eq A h v,angular_eq A h w]
  have he := (parallel_angular A h v).pairing (parallel_angular A h w)
    (A.geodesic u 0 1) (right_mem_Icc.mpr zero_le_one)
  simpa only [Exponential.ray,one_smul,zero_smul,A.angularD_zero,frame_pairing A.ortho] using he

lemma radial_value (h : ∀ t ∈ Icc (0:ℝ) 1,
    DifferentiableAt ℝ V (A.ray u t) ∧ ∀ a, fderiv ℝ V (A.ray u t) a +
      C.Γ (A.ray u t) a (V (A.ray u t)) = a) (v : E3)
    (hv : fderiv ℝ A.F 0 v = V (A.F 0)) :
    g (A.F u) (V (A.F u)) (V (A.F u)) = ‖u+v‖^2 := by
  let Y := fun t : ℝ => V (A.ray u t) - (t-1) • A.vel u t
  have hp : C.Parallel (A.ray u) (A.vel u) 1 Y := by
    intro t ht
    have hd := (h t ht).1.hasFDerivAt.comp_hasDerivAt t (A.tangent u t)
    refine (hd.sub (((hasDerivAt_id' t).sub_const 1).smul (A.equation u t))).congr_deriv ?_
    change fderiv ℝ V (A.ray u t) (A.vel u t) -
      ((t-1) • -(C.Γ (A.ray u t) (A.vel u t) (A.vel u t)) + (1:ℝ) • A.vel u t) = _
    rw [eq_sub_of_add_eq ((h t ht).2 (A.vel u t))]
    simp only [Y,one_smul,map_sub,map_smul,smul_neg]
    abel
  have he := hp.pairing hp (A.geodesic u 0 1) (right_mem_Icc.mpr zero_le_one)
  have hz : Y 0 = fderiv ℝ A.F 0 (u + v) := by
    simp [Y,Exponential.ray,Exponential.vel,hv,add_comm]
  have ho : Y 1 = V (A.F u) := by simp [Y,Exponential.ray]
  rw [ho,hz] at he
  simpa only [Exponential.ray,one_smul,zero_smul,frame_pairing A.ortho,
    real_inner_self_eq_norm_sq] using he

def flatAt (C : MetricConnection g) (V : E3 → E3) (ρ : E3 → ℝ) (x : E3) : Prop :=
  0 < ρ x ∧ g x (V x) (V x) = ρ x ^ 2 ∧ DifferentiableAt ℝ V x ∧
    (∀ a, fderiv ℝ V x a + C.Γ x a (V x) = a) ∧ (∀ a b c, C.curvature x a b c = 0)

lemma adapted (h : ∀ᶠ y in 𝓝 x, flatAt C V ρ y) (v : E3)
    (hv : fderiv ℝ A.F 0 v = V (A.F 0)) :
    ∀ᶠ u in 𝓝 (0:E3), ρ (A.F u) = ‖u + v‖ ∧
      ∀ a b, g (A.F u) (fderiv ℝ A.F u a) (fderiv ℝ A.F u b) = ⟪a,b⟫ := by
  have hx : A.F 0 = x := A.base
  have ht : ∀ᶠ u in 𝓝 (0:E3), flatAt C V ρ (A.F u) :=
    A.smooth.continuous.continuousAt.eventually (hx.symm ▸ h)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ht
  filter_upwards [ball_mem_nhds (0:E3) hr] with u hu
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : flatAt C V ρ (A.ray u t) := by
    apply hb
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
    rw [mem_ball,dist_zero_right] at hu
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hu
  have h₀ : flatAt C V ρ (A.F u) := hb hu
  refine ⟨?_,isometry A (fun t ht => (hs t ht).2.2.2.2)⟩
  apply (sq_eq_sq₀ h₀.1.le (norm_nonneg _)).mp
  exact h₀.2.1.symm.trans (radial_value A
    (fun t ht => ⟨(hs t ht).2.2.1,(hs t ht).2.2.2.1⟩) v hv)

end FlatNormal

end StationaryEnds.RiemannianAppendix.Blowdown
