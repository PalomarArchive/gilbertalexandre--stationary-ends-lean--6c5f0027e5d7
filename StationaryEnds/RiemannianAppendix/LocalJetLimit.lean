module

public import StationaryEnds.RiemannianAppendix.DiskTransitionJets

/-!
# Local calculus of smooth limits

Each germ records smooth convergence on some fixed open neighborhood.
Composition allows both maps to vary with scale.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℕ → E3 → V} {F : E3 → V} {x : E3}

def JetGerm (f : ℕ → E3 → V) (F : E3 → V) (x : E3) : Prop :=
  ∀ᶠ y in 𝓝 x, BoundedJets f y ∧ Tendsto (fun n => f n y) atTop (𝓝 (F y))

lemma around_nearby {Q : ℕ × E3 → Prop} (h : ∀ᶠ p in around x, Q p) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ p in around y, Q p := by
  obtain ⟨Z,hZ,U,hU,hq⟩ := eventually_prod_iff.mp h
  obtain ⟨V,hV,hVo,hx⟩ := _root_.mem_nhds_iff.mp (show {y | U y} ∈ 𝓝 x from hU)
  exact (hVo.eventually_mem hx).mono fun _ hy => eventually_prod_iff.mpr
    ⟨Z,hZ,(· ∈ V),hVo.eventually_mem hy,by intro n hn z hz; exact hq hn (hV hz)⟩

lemma JetLimit.local_limit {U : Set E3} (h : JetLimit f F U) (hx : x ∈ U) :
    JetGerm f F x :=
  (h.domain.eventually_mem hx).mono fun _ hy => ⟨h.bounded _ hy,h.pointwise _ hy⟩

namespace JetGerm

lemma near (h : JetGerm f F x) : ∀ᶠ y in 𝓝 x, JetGerm f F y := eventually_eventually_nhds.mpr h

lemma open_domain (h : JetGerm f F x) : ∃ U, x ∈ U ∧ JetLimit f F U := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact ⟨U,hx,ho,fun _ hy => (hU hy).1,fun _ hy => (hU hy).2⟩

lemma bounds (h : JetGerm f F x) : BoundedJets f x := h.self_of_nhds.1

lemma tendsto (h : JetGerm f F x) :
    Tendsto (fun p => f p.1 p.2) (around x) (𝓝 (F x)) := by
  obtain ⟨U,hx,hu⟩ := h.open_domain
  exact hu.tendsto hx

lemma fixed (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y) : JetGerm (fun _ => F) F x :=
  (eventually_eventually_nhds.mpr h).mono fun _ hy => ⟨BoundedJets.fixed hy,tendsto_const_nhds⟩

lemma identity (x : E3) : JetGerm (fun _ => id) id x :=
  fixed (Eventually.of_forall fun _ => contDiffAt_id)

lemma constant (v : V) : JetGerm (fun _ _ => v) (fun _ => v) x :=
  fixed (Eventually.of_forall fun _ => contDiffAt_const)

lemma congr {g : ℕ → E3 → V} {G : E3 → V} (h : JetGerm f F x)
    (he : ∀ᶠ p in around x, g p.1 p.2 = f p.1 p.2) (hG : G =ᶠ[𝓝 x] F) :
    JetGerm g G x := by
  unfold JetGerm
  filter_upwards [h.near,around_nearby he,hG] with y hy he' hG'
  refine ⟨hy.bounds.congr (around_germ (Q := fun n z => g n z = f n z) he'),?_⟩
  rw [hG']
  exact (hy.tendsto.comp (around_const y)).congr' (((around_const y).eventually he').mono
    fun _ h' => h'.symm)

lemma deriv [CompleteSpace V] (h : JetGerm f F x) :
    JetGerm (fun n => fderiv ℝ (f n)) (fderiv ℝ F) x := by
  obtain ⟨U,hx,hu⟩ := h.open_domain
  exact hu.deriv.local_limit hx

lemma smooth [CompleteSpace V] (h : JetGerm f F x) : ContDiffAt ℝ ∞ F x := by
  obtain ⟨U,hx,hu⟩ := h.open_domain
  exact hu.smooth.contDiffAt (hu.domain.mem_nhds hx)

lemma comp {a : ℕ → E3 → E3} {A : E3 → E3}
    (h : JetGerm f F (A x)) (ha : JetGerm a A x) :
    JetGerm (fun n => f n ∘ a n) (F ∘ A) x := by
  unfold JetGerm
  filter_upwards [ha.near,ha.smooth.continuousAt.eventually h.near] with y hy hF
  have ht : Tendsto (fun p : ℕ × E3 => (p.1,a p.1 p.2)) (around y) (around (A y)) :=
    tendsto_fst.prodMk hy.tendsto
  refine ⟨BoundedJets.of_moving ?_ ?_,(hF.tendsto.comp ht).comp (around_const y)⟩
  · exact ((ht.eventually hF.bounds.smooth).and hy.bounds.smooth).mono
      fun p hp => hp.1.comp (f := a p.1) p.2 hp.2
  · intro k
    exact (hF.bounds.moving ht k).comp (x := Prod.snd) (f := fun p => a p.1)
      (hy.bounds.moving (N := Prod.fst) (u := Prod.snd) tendsto_id k)

lemma bilinear {g : ℕ → E3 → W} {G : E3 → W}
    (L : V →L[ℝ] W →L[ℝ] Y) (h : JetGerm f F x) (hg : JetGerm g G x) :
    JetGerm (fun n y => L (f n y) (g n y)) (fun y => L (F y) (G y)) x := by
  unfold JetGerm
  filter_upwards [h.near,hg.near] with y hf hg'
  exact ⟨BoundedJets.bilinear L hf.bounds hg'.bounds,
    (apply_limit ((L.continuous.tendsto _).comp hf.tendsto) hg'.tendsto).comp (around_const y)⟩

lemma left (L : V →L[ℝ] W) (h : JetGerm f F x) :
    JetGerm (fun n y => L (f n y)) (fun y => L (F y)) x :=
  bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) (constant L) h

lemma compose_linear {b : ℕ → E3 → W →L[ℝ] Y} {a : ℕ → E3 → V →L[ℝ] W}
    {B : E3 → W →L[ℝ] Y} {A : E3 → V →L[ℝ] W}
    (hb : JetGerm b B x) (ha : JetGerm a A x) :
    JetGerm (fun n y => (b n y).comp (a n y)) (fun y => (B y).comp (A y)) x :=
  bilinear (ContinuousLinearMap.compL ℝ V W Y) hb ha

lemma sub {g : ℕ → E3 → V} {G : E3 → V} (h : JetGerm f F x) (hg : JetGerm g G x) :
    JetGerm (fun n => f n - g n) (F - G) x := by
  unfold JetGerm
  filter_upwards [h.near,hg.near] with y hf hg'
  exact ⟨hf.bounds.sub hg'.bounds,(hf.tendsto.sub hg'.tendsto).comp (around_const y)⟩

lemma smul {r : ℕ → E3 → ℝ} {R : E3 → ℝ} (hr : JetGerm r R x) (h : JetGerm f F x) :
    JetGerm (fun n y => r n y • f n y) (fun y => R y • F y) x :=
  bilinear (ContinuousLinearMap.lsmul ℝ ℝ (E := V)) hr h

lemma compose_form {b : ℕ → E3 → Bil3} {B : E3 → Bil3} {a : ℕ → E3 → E3} {A : E3 → E3}
    (hb : JetGerm b B (A x)) (ha : JetGerm a A x) :
    JetGerm (fun n => composeForm (b n) (a n)) (composeForm B A) x := by
  let rev : Bil3 →L[ℝ] Bil3 :=
    (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := (hb.comp ha).compose_linear ha.deriv
  have h₂ := (left rev h₁).compose_linear ha.deriv
  exact left rev h₂

end JetGerm

end StationaryEnds.RiemannianAppendix.Blowdown
