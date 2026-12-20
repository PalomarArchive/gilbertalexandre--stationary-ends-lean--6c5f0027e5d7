module

public import StationaryEnds.RiemannianAppendix.MinimizingJoin
public import StationaryEnds.RiemannianAppendix.ExteriorVariations

/-!
# Smooth geodesic exponentials and uniqueness along minimizing rays

The minimizing vectors need not be unique a priori. Compare the original
geodesic with the curve obtained by following another minimizer up to
their common endpoint and continuing on the original ray. No corners
and uniqueness of the geodesic ODE identify the two initial vectors.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)

def spray (y : E3 × E3) : E3 × E3 := (y.2, -(C.Γ y.1 y.2 y.2))

theorem spray_smooth : ContDiff ℝ ∞ C.spray := by
  let Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3 := C.Γ
  have h : ContDiff ℝ ∞ Γ := C.smoothΓ
  unfold spray
  rw [show C.Γ = Γ from rfl]
  fun_prop

variable {C}
theorem Geodesic.backwards {a b : ℝ} {q u p z : ℝ → E3}
    (h : C.Geodesic a b q u) (k : C.Geodesic a b p z)
    (hab : a ≤ b) (he : q b = p b) (he' : u b = z b) : u a = z a := by
  let f t := (q t,u t)
  let g' t := (p t,z t)
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f (C.spray (f t)) t :=
    (h.tangent _ ht).prodMk (h.motion _ ht)
  have hg (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g' (C.spray (g' t)) t :=
    (k.tangent _ ht).prodMk (k.motion _ ht)
  have hfc : ContinuousOn f (Icc a b) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g' (Icc a b) := fun t ht =>
    (hg t ht).continuousAt.continuousWithinAt
  let K := f '' Icc a b ∪ g' '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hfc).union
    (isCompact_Icc.image_of_continuousOn hgc)
  have hc : ContDiff ℝ 1 C.spray := C.spray_smooth.of_le (by simp)
  obtain ⟨_,hL⟩ := hc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  have hp := ODE_solution_unique_of_mem_Icc_left (s := fun _ => K) (v := fun _ => C.spray)
    (fun _ _ => hL) hfc (fun t ht => (hf t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ioc_subset_Icc_self ht,rfl⟩)
    hgc (fun t ht => (hg t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ioc_subset_Icc_self ht,rfl⟩) (Prod.ext he he')
  exact congrArg Prod.snd (hp (left_mem_Icc.mpr hab))

open Blowdown

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {x : X}

/-- The smooth exponential of this connection in an orthonormal tangent
chart. Reachability by minimizing vectors is a separate conclusion. -/
structure Exponential (C : MetricConnection g) (Φ : E3 ≃ₜ X) (x : X) where
  F : E3 → E3
  smooth : ContDiff ℝ ∞ F
  base : Φ (F 0) = x
  ortho : OrthonormalAt (g (F 0)) (fderiv ℝ F 0)
  equation : ∀ (v : E3) (t : ℝ),
    HasDerivAt (fun s : ℝ => fderiv ℝ F (s • v) v)
      (-(C.Γ (F (t • v)) (fderiv ℝ F (t • v) v) (fderiv ℝ F (t • v) v))) t

namespace Exponential

variable (A : C.Exponential Φ x)

def ray (v : E3) (s : ℝ) := A.F (s • v)

def vel (v : E3) (s : ℝ) := fderiv ℝ A.F (s • v) v

theorem tangent (v : E3) (s : ℝ) : HasDerivAt (A.ray v) (A.vel v s) s := by
  have hd : HasDerivAt (fun t : ℝ => t • v) v s := by
    simpa using (hasDerivAt_id' s).smul_const v
  exact (A.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hd

theorem geodesic (v : E3) (a b : ℝ) : C.Geodesic a b (A.ray v) (A.vel v) :=
  ⟨fun t _ => A.tangent v t,fun t _ => A.equation v t⟩

theorem speed (v : E3) (t : ℝ) :
    g (A.ray v t) (A.vel v t) (A.vel v t) = ‖v‖ ^ 2 := by
  rw [(A.geodesic v (min t 0) (max t 0)).speed
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩]
  simp only [ray,vel,zero_smul]
  have h : g (A.F 0) (fderiv ℝ A.F 0 v) (fderiv ℝ A.F 0 v) = ⟪v,v⟫ :=
    congrArg (fun B : Bil3 => B v v) A.ortho
  rw [h,real_inner_self_eq_norm_sq]

theorem unit_arc {v : E3} (hv : ‖v‖ = 1) (a b : ℝ) :
    C.UnitArc a b (A.ray v) (A.vel v) :=
  ⟨A.geodesic v a b,fun t _ => by rw [A.speed,hv,one_pow]⟩

theorem vel_inj : Function.Injective (fun v => A.vel v 0) := by
  intro v w he
  have hz : A.vel (v-w) 0 = 0 := by
    simp only [vel,zero_smul,map_sub] at he ⊢
    exact sub_eq_zero.mpr he
  have hh := A.speed (v-w) 0
  rw [hz,map_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v-w)]))

/-- Every point is the endpoint of a minimizing radial geodesic. -/
def Reaches : Prop := ∀ y : X, ∃ v : E3, Φ (A.F v) = y ∧ dist y x = ‖v‖

theorem reach (hr : A.Reaches) (y : X) :
    ∃ v : E3, Φ (A.F v) = y ∧ dist y x = ‖v‖ := hr y

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)

include h in
theorem length (v : E3) (t : ℝ) (ht : t ≤ 1) :
    dist (Φ (A.F v)) (Φ (A.F (t • v))) ≤ (1-t)*‖v‖ := by
  have he := h.segment_length ht (A.geodesic v t 1).admissible
  simp only [A.speed,sqrt_sq_eq_abs,abs_norm,intervalIntegral.integral_const,smul_eq_mul] at he
  simpa [ray] using he

def radialMap (h : Physical μ Φ g) (hr : A.Reaches) : RadialMap x where
  exp := Φ ∘ A.F
  cont := Φ.continuous.comp A.smooth.continuous
  center := A.base
  length := fun v t _ ht => A.length h v t ht
  minimizing := A.reach hr

variable (hr : A.Reaches)

theorem coordinates : (A.radialMap h hr).coord Φ = A.F := by
  funext v
  simp [RadialMap.coord,radialMap]

/-- Two equal-speed rays with the same endpoint coincide if the first
remains minimizing a little farther. -/
theorem unique_ray {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {s T : ℝ}
    (hs : s ∈ Ioo 0 T) (hmin : T • u ∈ (A.radialMap h hr).short)
    (he : A.ray u s = A.ray v s) : u = v := by
  have hd : dist (Φ (A.ray u T)) (Φ (A.ray v 0)) = T - 0 := by
    rw [show A.ray v 0 = A.F ((0:ℝ) • v) from rfl,zero_smul,A.base,sub_zero]
    have hm : dist (Φ (A.ray u T)) x = ‖T • u‖ := hmin
    rw [hm,norm_smul,hu,mul_one,Real.norm_of_nonneg (hs.1.trans hs.2).le]
  have hj : C.MinimizingJoin Φ 0 s T (A.ray v) (A.vel v) (A.ray u) (A.vel u) :=
    ⟨A.unit_arc hv 0 s,A.unit_arc hu s T,hs,he.symm,hd⟩
  exact A.vel_inj ((A.geodesic u 0 s).backwards (A.geodesic v 0 s)
    hs.1.le he (hj.no_corner h).symm)

theorem inj : InjOn (A.radialMap h hr).exp (A.radialMap h hr).uncut := by
  let G := A.radialMap h hr
  intro v hv w hw he
  have heq : ‖v‖ = ‖w‖ := by
    rw [← show dist (G.exp v) x = ‖v‖ from G.uncut_short hv,
      ← show dist (G.exp w) x = ‖w‖ from G.uncut_short hw]
    exact congrArg (fun y => dist y x) he
  by_cases hn : ‖v‖ = 0
  · exact (norm_eq_zero.mp hn).trans (norm_eq_zero.mp (heq.symm.trans hn)).symm
  have hp := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hn)
  obtain ⟨T,hT,_,hm⟩ := G.extension hv hp (‖v‖+1) (by linarith)
  obtain ⟨h₁,hv'⟩ := RadialMap.unit_vector hp
  obtain ⟨h₂,hw'⟩ := RadialMap.unit_vector (hp.trans_eq heq)
  have hs : A.ray (‖v‖⁻¹ • v) ‖v‖ = A.ray (‖w‖⁻¹ • w) ‖v‖ := by
    rw [ray,hv',ray,show ‖v‖ • ‖w‖⁻¹ • w = w by rwa [heq]]
    exact Φ.injective he
  have hh := A.unique_ray h hr h₁ h₂ ⟨hp,hT⟩ hm hs
  replace hh := congrArg (fun u => ‖v‖ • u) hh
  rwa [hv',show ‖v‖ • ‖w‖⁻¹ • w = w by rwa [heq]] at hh

end Exponential
end MetricConnection
end StationaryEnds.RiemannianAppendix
