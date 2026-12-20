module

public import StationaryEnds.RiemannianAppendix.SurfaceTransgression

/-!
# Total curvature of a metric cut face

The positive change of frame has the physical area density as
its inverse determinant. The connection transgression therefore
integrates to the difference of the two total curvatures.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection Blowdown

namespace Cut

theorem Surface.Reference.determinant {n : E3} {q : Surface.Basis2}
    (h : Surface.Reference n q) {G : Bil3} (hs : ∀ u v, G u v = G v u)
    {u v : E3} (hu : ⟪n,u⟫ = 0) (hv : ⟪n,v⟫ = 0) :
    √(determinant2 G u v) =
      Surface.areaRatio G q * √(determinant2 (innerSL ℝ) u v) := by
  have ho : determinant2 (innerSL ℝ) q.1 q.2 = 1 := by
    rw [determinant2,h.aa,h.bb,h.ab]
    norm_num
  have ht := h.oriented
  obtain ⟨a,b,rfl⟩ := Surface.tangent_expansion h.unit h.first h.second hu (ht ▸ one_ne_zero)
  obtain ⟨c,d,rfl⟩ := Surface.tangent_expansion h.unit h.first h.second hv (ht ▸ one_ne_zero)
  rw [determinant_change _ _ (hs _ _),determinant_change _ _
    (h.ba.trans h.ab.symm),ho,mul_one,sqrt_mul (sq_nonneg _),Surface.areaRatio,mul_comm]

namespace FaceAtlas

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)

include B

theorem neighborhood {x : E3} (hx : x ∈ face Φ P) : T.strip Φ ∈ 𝓝 x := by
  have heq : T.pull Φ x = T.t :=
    T.boundary B.scale (P.frontier_subset (T.closed B.scale) hx)
  have hw := B.regular
  have ht : |T.pull Φ x - T.t| < w/20 := by rw [heq,sub_self,abs_zero]; positivity
  exact ((T.cont.comp Φ.continuous).sub continuous_const).abs.continuousAt (ge_mem_nhds ht)

theorem unit_near {x : E3} (hx : x ∈ face Φ P) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (normal (T.pull Φ)) y ∧ ‖normal (T.pull Φ) y‖ = 1 := by
  filter_upwards [neighborhood B hx] with y hy
  have hn : fderiv ℝ (T.pull Φ) y ≠ 0 := by
    intro h
    have hh := C.normalized_speed (B.F.positive y hy)
    rw [h] at hh
    exact zero_ne_one hh
  exact ⟨normal_smooth (B.F.regular _ hy) hn,normal_unit hn⟩

theorem regular_transgression :
    RegularForm (face Φ P) (transgression C (normal (T.pull Φ))) :=
  fun _ hx => (transgression_smooth C (unit_near B hx)).of_le (by simp)

theorem element_ratio (Y : FacePatch Φ P) {z : Plane} (hz : z ∈ Y.K) :
    Y.element g z = density (g (Y.B z)) (normal (T.pull Φ)) (Y.B z) *
      Y.element (fun _ => innerSL ℝ) z := by
  have h := (unit_near B (Y.face hz)).self_of_nhds
  have hr := reference_basis h.2 (seed_ne _ _)

  have ht (u : Plane) : ⟪normal (T.pull Φ) (Y.B z),fderiv ℝ Y.B z u⟫ = 0 := by
    rw [normal_dot,Y.tangent B.F B.scale B.regular hz u,mul_zero]
  have he := hr.determinant (C.symm (Y.B z)) (ht (1,0)) (ht (0,1))
  rw [FacePatch.element,FacePatch.element,← mul_div_assoc]
  exact congrArg (· / R^2) he

variable [ProperSpace X] [PreconnectedSpace X]

theorem transgression_value {x : E3} (hx : x ∈ face Φ P) :
    let N := normal (T.pull Φ)
    R^2 * (curl N (transgression C N) x + gauss N x) =
      density (g x) N x * intrinsic T C Φ x := by
  have hs := mem_of_mem_nhds (neighborhood B hx)
  have he := (embedded B).transgression_formula C hx (B.F.regular _ hs) (B.F.positive _ hs)
    (unit_near B hx)
  dsimp only
  rw [he,intrinsic_eq B.F B.scale B.regular (P.frontier_subset (T.closed B.scale) hx),
    RegularCut.levelK,Φ.symm_apply_apply]
  ring


omit [PreconnectedSpace X] in
theorem transfer {f h : E3 → ℝ} (hf : ContinuousOn f (face Φ P)) (hh : ContinuousOn h (face Φ P))
    (he : ∀ x ∈ face Φ P, R^2 * f x = density (g x) (normal (T.pull Φ)) x * h x) :
    (∫ x : face Φ P, f x.val ∂A.euclidean) =
      ∫ x : face Φ P, h x.val ∂A.area g := by
  have hf' := A.integrable_total (m := fun _ => innerSL ℝ) continuous_const B.scale hf
  have hh' := A.integrable_total C.smooth.continuous B.scale hh
  rw [A.euclidean_eq,A.integral_formula continuous_const hf',
    A.integral_formula C.smooth.continuous hh',Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (A.cell_measurable i) ?_
  intro z hz
  have hu := A.cell_subset i hz
  have hx : (A.patch i).B z ∈ face Φ P := (A.patch i).face hu
  dsimp only
  rw [element_ratio B _ hu,mul_left_comm,he _ hx]
  ring


theorem integral_gauss :
    (∫ x : face Φ P, gauss (normal (T.pull Φ)) x.val ∂A.euclidean) =
      ∫ x : face Φ P, intrinsic T C Φ x.val ∂A.area g := by
  let N := normal (T.pull Φ)
  let W := transgression C N
  have he := embedded B
  have hw := regular_transgression B
  have hc : ContinuousOn (curl N W) (face Φ P) := fun _ hx =>
    (curl_continuous (he.smooth hx).continuousAt (hw _ hx)).continuousWithinAt
  have hg : ContinuousOn (gauss N) (face Φ P) := fun _ hx =>
    (he.gauss_smooth hx).continuousAt.continuousWithinAt
  have hk : ContinuousOn (intrinsic T C Φ) (face Φ P) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (curvature_continuous B.F B.scale B.regular)
  have h := A.transfer B (hc.add hg) hk (fun _ hx => transgression_value B hx)
  simp only [Pi.add_apply] at h
  rw [integral_add (A.integrable_on_face B.scale hc) (A.integrable_on_face B.scale hg),
    A.stokes B W hw,zero_add] at h
  exact h

theorem euclidean_gauss
    (hz : (∫ x : face Φ P, intrinsic T C Φ x.val ∂A.area g) = 0) :
    (∫ x : face Φ P, gauss (normal (T.pull Φ)) x.val ∂A.euclidean) = 0 :=
  (A.integral_gauss B).trans hz

end FaceAtlas
end Cut

end StationaryEnds.RiemannianAppendix
