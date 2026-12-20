module

public import StationaryEnds.RiemannianAppendix.FiberPotential
public import StationaryEnds.RiemannianAppendix.AngularDifferential

/-!
# Intrinsic length on the universal cover

An angular lift of a smooth physical arc is differentiable at all
interior parameters by the immersion theorem. Bounds for the pulled
back differential then integrate along the original arc.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Fiber

theorem dominated {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hd : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f x ∧
      |deriv f x| ≤ g x) : |f 1 - f 0| ≤ ∫ x in (0:ℝ)..1, g x := by
  let u := IccExtend zero_le_one (fun t : Icc (0:ℝ) 1 => g t)
  have hu : Continuous u := continuous_IccExtend_iff.mpr hg.domRestrict
  let F := fun t => ∫ x in (0:ℝ)..t, u x
  have hF (t) : HasDerivAt F (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
  have he : EqOn u g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => IccExtend_of_mem _ _ ht
  have hm (v : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 1))
      (hh : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ v t ∧ deriv v t ≤ g t) :
      v 1 - v 0 ≤ ∫ x in (0:ℝ)..1, g x := by
    have h : MonotoneOn (fun t => F t - v t) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.continuousOn.sub hv)
      · rw [interior_Icc]
        exact fun t ht => ((hF t).differentiableAt.sub (hh t ht).1).differentiableWithinAt
      rw [interior_Icc]
      intro t ht
      rw [((hF t).sub (hh t ht).1.hasDerivAt).deriv,he (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht)]
      exact sub_nonneg.mpr (hh t ht).2
    have h' := h (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    dsimp only [F] at h'
    rw [intervalIntegral.integral_same,intervalIntegral.integral_congr he] at h'
    linarith
  refine abs_le'.mpr ⟨hm f hf (fun t ht => ⟨(hd t ht).1,
    (le_abs_self _).trans (hd t ht).2⟩),?_⟩
  simpa only [Pi.neg_apply,neg_sub,neg_sub_neg] using hm (-f) hf.neg (fun t ht =>
    ⟨(hd t ht).1.neg,by rw [show deriv (-f) t = -deriv f t from (hd t ht).1.hasDerivAt.neg.deriv]; exact (neg_le_abs _).trans (hd t ht).2⟩)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable (A : Angles Φ P) (B : MetricFace C Φ μ P)

theorem left_inverse (z : Plane) :
    ∃ F : E3 → Plane, DifferentiableAt ℝ F (A.u z) ∧ ∀ᶠ x in 𝓝 z, F (A.u x) = x := by
  let L := fderiv ℝ A.u z
  have hi : Function.Injective L.toLinearMap := A.immersion z
  obtain ⟨p,hp⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let H := p.toContinuousLinearMap
  have hd : HasFDerivAt (H ∘ A.u) (ContinuousLinearMap.id ℝ Plane) z := by
    have he : H.comp L = ContinuousLinearMap.id ℝ Plane :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hp v
    rw [← he]
    exact H.hasFDerivAt.comp z (A.regular_u z).hasFDerivAt
  have hh := (H.contDiff.comp A.smooth).contDiffAt.hasStrictFDerivAt hd (by norm_num)
  have hs : HasStrictFDerivAt (H ∘ A.u) (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) z := hh
  let e := hs.toOpenPartialHomeomorph _
  have hz : z ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hy : (H ∘ A.u) z ∈ e.target := e.map_source hz
  have hd' : ContDiffAt ℝ 2 e.symm (H (A.u z)) :=
    e.contDiffAt_symm hy (by
      have he : e.symm ((H ∘ A.u) z) = z := e.left_inv hz
      exact he.symm ▸ hs.hasFDerivAt) (H.contDiff.comp A.smooth).contDiffAt
  refine ⟨e.symm ∘ H,(hd'.differentiableAt (by norm_num)).comp (A.u z) H.differentiableAt,?_⟩
  filter_upwards [e.open_source.mem_nhds hz] with x hx using e.left_inv hx

include A in
def Differential (u : Plane → ℝ) (K : ℝ) :=
    Differentiable ℝ u ∧ ∀ z v, |fderiv ℝ u z v| ≤ K * normAt g (A.u z,fderiv ℝ A.u z v)

theorem Differential.increment {K : ℝ} {u : Plane → ℝ} (h : Differential (g := g) A u K)
    {γ : ℝ → E3} (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    {p : ℝ → Plane} (hp : ContinuousOn p (Icc 0 1))
    (he : ∀ t ∈ Icc (0:ℝ) 1, A.u (p t) = γ t) (C : MetricConnection g) :
    |u (p 1) - u (p 0)| ≤ K * arcLength g γ := by
  rw [arcLength,← intervalIntegral.integral_const_mul]
  refine dominated (h.1.continuous.comp_continuousOn hp) (continuousOn_const.mul ?_) ?_
  · intro t ht
    have hd : ContinuousAt (deriv γ) t :=
      ((hc t ht).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact (C.continuous_normAt.continuousAt.comp
      ((hc t ht).continuousAt.prodMk hd)).continuousWithinAt
  intro t ht
  have h' := Ioo_subset_Icc_self ht
  have hnh := Icc_mem_nhds ht.1 ht.2
  have hn := hp.continuousAt hnh
  have ha : A.u ∘ p =ᶠ[𝓝 t] γ := by filter_upwards [hnh] with v hv using he v hv
  obtain ⟨G,hG,hG'⟩ := left_inverse A (p t)
  have hq : p =ᶠ[𝓝 t] G ∘ γ := by
    filter_upwards [hn hG',ha] with v hv hm
    exact hv.symm.trans (congrArg G hm)
  have hd : DifferentiableAt ℝ p t :=
    ((show DifferentiableAt ℝ G (γ t) by rw [← he t h']; exact hG).comp t
      ((hc _ h').differentiableAt one_ne_zero)).congr_of_eventuallyEq hq
  have hs := (h.1 _).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have hh := (A.regular_u _).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  refine ⟨hs.differentiableAt,?_⟩
  rw [hs.deriv,← he t h',← ha.deriv_eq,hh.deriv]
  exact h.2 _ _

variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

theorem axes (γ : ℝ → B.Point) (hc : ContinuousOn γ (Icc 0 1)) :
    ∃ p : ℝ → Plane, ContinuousOn p (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, A.point B (p t) = γ t := by
  obtain ⟨a,ha⟩ := Lift.exists_lift hc (A.chart B).symm.continuous.fst
  obtain ⟨b,hb⟩ := Lift.exists_lift hc (A.chart B).symm.continuous.snd
  refine ⟨fun t => (a t,b t),ha.cont.prodMk hb.cont,fun t ht => ?_⟩
  rw [← A.chart_apply]
  exact (A.chart B).toEquiv.eq_symm_apply.mp (Prod.ext (ha.coe _ ht) (hb.coe _ ht))

include B in
theorem lift_arc (γ : ℝ → E3) (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Φ (γ t) ∈ frontier P.U) :
    ∃ p : ℝ → Plane, ContinuousOn p (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, A.u (p t) = γ t := by
  let : CompactSpace B.Point := (A.chart B).compactSpace
  let q := IccExtend zero_le_one (fun t : Icc (0:ℝ) 1 => (⟨γ t,hs _ t.property⟩ : B.Point))
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : (q t).x = γ t := by
    unfold q
    rw [IccExtend_of_mem _ _ ht]
  have hi : Function.Injective (fun p : B.Point => p.x) := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ (h : x = y)
    subst y
    rfl
  have hq : ContinuousOn q (Icc 0 1) :=
    (B.coordinates_continuous.isClosedEmbedding hi).isEmbedding.continuousOn_iff.mpr
      ((show ContinuousOn γ (Icc 0 1) from fun _ ht => (hc _ ht).continuousAt.continuousWithinAt).congr
        he)
  obtain ⟨p,hp,hp'⟩ := axes A B q hq
  exact ⟨p,hp,fun t ht => (congrArg MetricFace.Point.x (hp' t ht)).trans (he t ht)⟩

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
