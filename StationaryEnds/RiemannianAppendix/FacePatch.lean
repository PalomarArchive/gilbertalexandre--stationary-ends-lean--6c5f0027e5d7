module

public import StationaryEnds.RiemannianAppendix.FlowCollar
public import StationaryEnds.RiemannianAppendix.AngularPair

/-!
# Parametrizations of the actual cut faces

The selected component of the sublevel may exclude other components.
Using both directions of the flow identifies a neighborhood of each
face in the level set. The inverse function theorem then produces
finitely many regular Cartesian patches covering that face.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}

namespace Flow

variable [BorelSpace X] [LocallyConnectedSpace X] (F : Flow T) (hw : 0 < w) (hR : 0 < R)

include hw

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem lower_path {x : X} (hx : T.f o x = T.t)
    {s : ℝ} (hs : s ∈ Icc (-width w) 0) :
    F.H s x ∈ T.core ↔ x ∈ T.core := by
  let V := (fun t => F.H t x) '' Icc s 0
  have h₁ : F.H s x ∈ V := mem_image_of_mem _ (left_mem_Icc.mpr hs.2)
  have h₂ : x ∈ V := ⟨0,right_mem_Icc.mpr hs.2,F.zero x⟩
  have h₃ : IsPreconnected V := isPreconnected_Icc.image _ (F.along x).continuousOn


  have hsub : V ⊆ {y | T.f o y ≤ T.t} := by
    rintro _ ⟨t,ht,rfl⟩
    change T.f o (F.H t x) ≤ T.t
    rw [F.level hw (by rw [hx,sub_self,abs_zero]; exact (width_pos hw).le)
      (abs_le.mpr ⟨hs.1.trans ht.1,ht.2.trans (width_pos hw).le⟩),hx]
    exact add_le_of_nonpos_right ht.2
  constructor
  · intro h
    unfold RegularCut.core Average.K
    rw [connectedComponentIn_eq h]
    exact h₃.subset_connectedComponentIn h₁ hsub h₂
  · intro h
    unfold RegularCut.core Average.K
    rw [connectedComponentIn_eq h]
    exact h₃.subset_connectedComponentIn h₂ hsub h₁

include F hR

theorem face_near {P : Side T.core} {x : X} (hx : x ∈ frontier P.U) :
    ∀ᶠ y in 𝓝 x, T.f o y = T.t → y ∈ frontier P.U := by
  have hw' := width_pos hw
  have h₀ := P.frontier_subset (T.closed hR) hx
  have h₁ := (F.lower_path hw (T.boundary hR h₀)
    (left_mem_Icc.mpr (neg_nonpos.mpr hw'.le))).mpr ((T.closed hR).frontier_subset h₀)
  have h₂ : T.f o (F.H (-width w) x) < T.t := by
    rw [F.face_level hw hR h₀ (by rw [abs_neg,abs_of_pos hw'])]
    linarith


  have hm := (F.atTime (-width w)).continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (T.inside h₁ h₂))
  have hp := (F.atTime (width w)).continuousAt.preimage_mem_nhds
    ((P.isOpen (T.closed hR)).mem_nhds (F.positive_side hw hR P hx))
  filter_upwards [hm,hp] with y hy hy' he
  have hy₀ := (F.lower_path hw he (left_mem_Icc.mpr (neg_nonpos.mpr hw'.le))).mp hy
  refine F.side_of_positive hw hR ⟨subset_closure hy₀,?_⟩ P hy'
  intro h
  have hn := (F.along y).continuousAt
    (x := 0) (mem_interior_iff_mem_nhds.mp (show F.H 0 y ∈ interior T.core by rwa [F.zero]))
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (show (fun s => F.H s y) ⁻¹' T.core ∈ 𝓝 0 from hn)
  let t := min (δ/2) (width w)
  have ht : 0 < t := lt_min (by positivity) hw'
  have hi := T.sublevel (hh (show t ∈ ball (0:ℝ) δ by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)))
  change T.f o (F.H t y) ≤ T.t at hi
  rw [F.level hw (by rw [he,sub_self,abs_zero]; exact hw'.le)
    (by rw [abs_of_pos ht]; exact min_le_right _ _),he] at hi
  linarith

end Flow
/-- The differential of the level function is the first coordinate
of an invertible linear map. -/
theorem level_linear {f : E3 → ℝ} {x : E3} (hp : 0 < C.gradientSq f x) :
    ∃ e : E3 ≃L[ℝ] ℝ × Plane, ∀ u, (e u).1 = fderiv ℝ f x u := by
  let L := (fderiv ℝ f x).prod ((g x (C.axis f x 0)).prod (g x (C.axis f x 1)))
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h₀ : g x (C.axis f x 0) v = 0 := congrArg (fun z => z.2.1) hv
    have h₁ : g x (C.axis f x 1) v = 0 := congrArg (fun z => z.2.2) hv
    have h₂ : fderiv ℝ f x v = 0 := congrArg Prod.fst hv
    rw [← C.gradient_pair,C.normal,map_smul,smul_apply,smul_eq_mul] at h₂
    have h₃ := (mul_eq_zero.mp h₂).resolve_left (Real.sqrt_pos.mpr hp).ne'
    have h := frame_resolution (C.adapted_ortho f x) v
    rw [Fin.sum_univ_three] at h
    simp only [axis] at h₀ h₁ h₃
    simpa [h₀,h₁,h₃] using h.symm
  have hf : Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × Plane) := by
    simp [E3,Plane,Module.finrank_prod]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) hf).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),fun _ => rfl⟩

/-- A compact chart on a single face, smooth up to a neighborhood of
the parameter set. The linear map p recovers the two parameters. -/
structure FacePatch (Φ : E3 ≃ₜ X) {S : Set X} (P : Side S) where
  K : Set Plane
  compact : IsCompact K
  B : Plane → E3
  p : E3 →L[ℝ] Plane
  regular : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 1 B z ∧
    Φ (B z) ∈ frontier P.U ∧ p (B z) = z

namespace FacePatch

omit [MeasurableSpace X]

variable {S : Set X} {P : Side S} (B : FacePatch Φ P)

def image := (Φ ∘ B.B) '' B.K

theorem smooth {u : Plane} (hu : u ∈ B.K) : ContDiffAt ℝ 1 B.B u :=
  (B.regular u hu).self_of_nhds.1

theorem face {u : Plane} (hu : u ∈ B.K) : Φ (B.B u) ∈ frontier P.U :=
  (B.regular u hu).self_of_nhds.2.1

theorem project {u : Plane} (hu : u ∈ B.K) : B.p (B.B u) = u :=
  (B.regular u hu).self_of_nhds.2.2

theorem inj : InjOn B.B B.K :=
  fun _ hu _ hv he => (B.project hu).symm.trans ((congrArg B.p he).trans (B.project hv))

theorem image_compact : IsCompact B.image :=
  B.compact.image_of_continuousOn (Φ.continuous.comp_continuousOn fun _ hu =>
    (B.smooth hu).continuousAt.continuousWithinAt)

theorem image_subset : B.image ⊆ frontier P.U := image_subset_iff.mpr fun _ hu => B.face hu

theorem immersion {u : Plane} (hu : u ∈ B.K) (v : Plane) :
    B.p (fderiv ℝ B.B u v) = v := by
  have he : B.p ∘ B.B =ᶠ[𝓝 u] id := (B.regular u hu).mono (fun _ h => h.2.2)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u (B.p.differentiableAt)
    ((B.smooth hu).differentiableAt one_ne_zero),B.p.fderiv,fderiv_id] at h
  exact DFunLike.congr_fun h v

end FacePatch

structure FaceAtlas (Φ : E3 ≃ₜ X) {S : Set X} (P : Side S) where
  n : ℕ
  patch : Fin n → FacePatch Φ P
  cover : frontier P.U ⊆ ⋃ i, (patch i).image

namespace GradientFlow

variable [BorelSpace X] [LocallyConnectedSpace X]
variable (F : GradientFlow C Φ T) (hR : 0 < R) (hw : 0 < w)
include F hR hw

theorem patch {P : Side T.core} {x : E3} (hx : Φ x ∈ frontier P.U) :
    ∃ B : FacePatch Φ P, ∀ᶠ y in 𝓝 (Φ x), y ∈ frontier P.U → y ∈ B.image := by
  have h₀ := P.frontier_subset (T.closed hR) hx
  have hs : x ∈ T.strip Φ := by simpa using face_strip (Φ := Φ) hR hw h₀
  obtain ⟨e,he⟩ := level_linear (F.positive x hs)
  let p : E3 →L[ℝ] Plane := (ContinuousLinearMap.snd ℝ ℝ Plane).comp e.toContinuousLinearMap
  let f := fun y => (T.pull Φ y - T.t,p y)
  have hc : ContDiffAt ℝ 1 f x :=
    (((F.regular x hs).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).sub contDiffAt_const).prodMk
      p.contDiff.contDiffAt
  have hd : HasFDerivAt f e.toContinuousLinearMap x := by
    have h₁ := ((F.regular x hs).differentiableAt (by simp)).hasFDerivAt.sub_const T.t
    refine (h₁.prodMk p.hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun u => Prod.ext (he u).symm rfl
  let D := hc.toOpenPartialHomeomorph f hd one_ne_zero
  have hm : x ∈ D.source := hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have hf : f x = (0,p x) := Prod.ext (sub_eq_zero.mpr (T.boundary hR h₀)) rfl
  let B := fun u : Plane => D.symm (0,u)
  have hb : B (p x) = x := by unfold B; rw [← hf]; exact D.left_inv hm
  have ht : (0,p x) ∈ D.target := hf ▸ D.map_source hm
  have hi : ContDiffAt ℝ 1 D.symm (0,p x) := by
    rw [← hf]
    exact hc.to_localInverse hd one_ne_zero
  have hb' : ContDiffAt ℝ 1 B (p x) := hi.comp (p x) (contDiffAt_const.prodMk contDiffAt_id)
  have hn : ∀ᶠ u in 𝓝 (p x), ContDiffAt ℝ 1 B u ∧ Φ (B u) ∈ frontier P.U ∧ p (B u) = u := by
    have hφ : Tendsto (Φ ∘ B) (𝓝 (p x)) (𝓝 (Φ x)) := by
      simpa [Function.comp_apply,hb] using
        (Φ.continuous.continuousAt.comp hb'.continuousAt).tendsto
    have hu : ∀ᶠ u : Plane in 𝓝 (p x), ((0:ℝ),u) ∈ D.target :=
      (continuous_const.prodMk continuous_id).continuousAt (D.open_target.mem_nhds ht)
    filter_upwards [hb'.eventually (by simp),hφ.eventually (F.toFlow.face_near hw hR hx),hu]
      with u hu hτ hu'
    have he' : f (B u) = (0,u) := D.right_inv hu'
    exact ⟨hu,hτ (sub_eq_zero.mp (congrArg Prod.fst he')),congrArg Prod.snd he'⟩
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hn
  let K := closedBall (p x) (δ/2)
  have hk : ∀ u ∈ K, ∀ᶠ z in 𝓝 u, ContDiffAt ℝ 1 B z ∧
      Φ (B z) ∈ frontier P.U ∧ p (B z) = z :=
    fun u hu => mem_of_superset (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith : δ/2 < δ) hu)) hh
  let A : FacePatch Φ P := ⟨K,isCompact_closedBall _ _,B,p,hk⟩
  refine ⟨A,?_⟩
  have hsymm : Tendsto Φ.symm (𝓝 (Φ x)) (𝓝 x) := by simpa using Φ.symm.continuous.tendsto (Φ x)
  filter_upwards [hsymm.eventually (D.open_source.mem_nhds hm),
    ((p.continuous.tendsto _).comp hsymm).eventually
      (closedBall_mem_nhds (p x) (by positivity : 0 < δ/2))] with y hy hy' hface
  have hy₀ := P.frontier_subset (T.closed hR) hface
  have hy₁ : f (Φ.symm y) = (0,p (Φ.symm y)) := by
    simp [f,RegularCut.pull,T.boundary hR hy₀]
  refine ⟨p (Φ.symm y),hy',?_⟩
  change Φ (D.symm (0,p (Φ.symm y))) = y
  rw [← hy₁,show D.symm (f (Φ.symm y)) = Φ.symm y from D.left_inv hy,Φ.apply_symm_apply]

theorem atlas [ProperSpace X] (P : Side T.core) : Nonempty (FaceAtlas Φ P) := by
  classical
  let U := fun B : FacePatch Φ P => interior {y | y ∈ frontier P.U → y ∈ B.image}
  have hc : frontier P.U ⊆ ⋃ B, U B := by
    intro x hx
    obtain ⟨y,rfl⟩ := Φ.surjective x
    obtain ⟨B,hB⟩ := F.patch hR hw hx
    exact mem_iUnion.mpr ⟨B,mem_interior_iff_mem_nhds.mpr hB⟩
  have hp := (T.compact hR).of_isClosed_subset isClosed_frontier (P.frontier_mem (T.closed hR))
  obtain ⟨Z,hZ⟩ := hp.elim_finite_subcover U (fun _ => isOpen_interior) hc
  let e := Fintype.equivFin Z
  refine ⟨⟨_,fun i => (e.symm i).val,?_⟩⟩
  intro x hx
  obtain ⟨B,hB,h⟩ := mem_iUnion₂.mp (hZ hx)
  exact mem_iUnion.mpr ⟨e ⟨B,hB⟩,by rw [e.symm_apply_apply]; exact interior_subset h hx⟩

end GradientFlow

end Cut

end StationaryEnds.RiemannianAppendix
