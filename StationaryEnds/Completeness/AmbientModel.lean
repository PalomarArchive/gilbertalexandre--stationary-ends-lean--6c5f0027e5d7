module

public import StationaryEnds.Completeness.StationaryProduct

/-!
# Smooth stationary models near an arbitrary point

At a boundary point we require a coordinate embedding into Euclidean
space with smooth extensions of the ordinary spatial coefficients.
This allows the usual half-space charts. A cutoff turns any local
extension into a globally smooth stationary model without changing its
data near the chosen point. In the interior the given atlas supplies
these extensions directly.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

lemma smooth_extension {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E3 → Y}
    (h : ∀ᶠ z in 𝓝 v, ContDiffAt ℝ ∞ f z) :
    ∃ f' : E3 → Y, ContDiff ℝ ∞ f' ∧ f' =ᶠ[𝓝 v] f := by
  obtain ⟨U,hU,ho,hv⟩ := _root_.mem_nhds_iff.mp h
  obtain ⟨K,hK,hs,hK'⟩ := exists_compact_between isCompact_singleton ho
    (singleton_subset_iff.mpr hv)
  obtain ⟨L,hL,ht,hL'⟩ := exists_compact_between hK ho hK'
  obtain ⟨χ,hχ,_,hc,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hK.isClosed ht
  refine ⟨fun z => χ z • f z,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hU hx)
    have hx' : x ∈ Lᶜ := fun h => hx (hL' h)
    apply (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx'] with z hz
    have hn : χ z = 0 := Function.notMem_support.mp (by
      rw [hc]
      exact fun h => hz (interior_subset h))
    rw [hn,zero_smul]
  filter_upwards [mem_interior_iff_mem_nhds.mp (hs rfl)] with z hz
  rw [(he z).mp hz,one_smul]

structure Compatible (S : ProductMetric G) (φ : X → E3) (g : E3 → Bil3)
    (N : E3 → ℝ) (α : Form) (U : Set X) : Prop where
  regular : ∀ i, ∀ v ∈ (A.patch i).source, A.patch i v ∈ U → LocalChart (φ ∘ A.patch i) v
  metric : ∀ i, ∀ v ∈ (A.patch i).source, A.patch i v ∈ U →
    G.form i v = pullForm g (φ ∘ A.patch i) v
  norm : ∀ y ∈ U, y ∉ A.boundary → S.norm y = N (φ y)
  shift : ∀ i, ∀ v ∈ (A.patch i).source, A.patch i v ∈ U → ∀ u,
    S.form i v u = α (φ (A.patch i v)) (fderiv ℝ (φ ∘ A.patch i) v u)

structure LocalData (S : ProductMetric G) (x : X) where
  coord : X → E3
  region : Set X
  contains : x ∈ region
  open_region : IsOpen region
  continuous : ContinuousOn coord region
  inj : InjOn coord region
  g : E3 → Bil3
  lapse : E3 → ℝ
  form : Form
  regular : ∀ᶠ y in 𝓝 (coord x), ContDiffAt ℝ ∞ g y ∧
    (∀ u w, g y u w = g y w u) ∧ (∀ u, u ≠ 0 → 0 < g y u u) ∧
    ContDiffAt ℝ ∞ lapse y ∧ 0 < lapse y ∧ ContDiffAt ℝ ∞ form y
  compatible : Compatible S coord g lapse form region

def SmoothBoundary (S : ProductMetric G) :=
  ∀ x ∈ A.boundary, Nonempty (LocalData S x)

structure Model (S : ProductMetric G) (x : X) where
  coord : X → E3
  region : Set X
  contains : x ∈ region
  open_region : IsOpen region
  continuous : ContinuousOn coord region
  inj : InjOn coord region
  g : E3 → Bil3
  lapse : E3 → ℝ
  form : Form
  field : Spacetime.Field g lapse form
  compatible : Compatible S coord g lapse form region

lemma LocalData.extend (T : LocalData S x) :
    ∃ M : Model S x, M.coord = T.coord ∧ M.region ⊆ T.region := by
  obtain ⟨U,hU,ho,hv⟩ := _root_.mem_nhds_iff.mp T.regular
  obtain ⟨g,C,_,hg⟩ := extend_metric isCompact_singleton ho (singleton_subset_iff.mpr hv)
    (g := T.g) (fun _ h => (hU h).1) (fun _ h => (hU h).2.1) (fun _ h => (hU h).2.2.1)
  obtain ⟨A',hA,hA'⟩ := smooth_extension
    (f := T.form) (T.regular.mono fun _ h => h.2.2.2.2.2)
  obtain ⟨ℓ,hℓ,hℓ'⟩ := smooth_extension (f := Real.log ∘ T.lapse)
    (T.regular.mono fun _ h => h.2.2.2.1.log h.2.2.2.2.1.ne')
  let N := Real.exp ∘ ℓ
  have hN : N =ᶠ[𝓝 (T.coord x)] T.lapse := by
    filter_upwards [hℓ',T.regular] with y hy hs
    rw [show N y = exp (ℓ y) from rfl,hy,Function.comp_apply,Real.exp_log hs.2.2.2.2.1]
  have hf : Spacetime.Field g N A' := ⟨C,hℓ.exp,fun _ => exp_pos _,hA⟩
  have hc := T.continuous.continuousAt (T.open_region.mem_nhds T.contains)
  have hh : ∀ᶠ y in 𝓝 x, y ∈ T.region ∧ g (T.coord y) = T.g (T.coord y) ∧
      N (T.coord y) = T.lapse (T.coord y) ∧ A' (T.coord y) = T.form (T.coord y) :=
    (eventually_mem_set.mpr (T.open_region.mem_nhds T.contains)).and
      (hc.eventually ((hg _ rfl).and (hN.and hA')))
  obtain ⟨V,hV,hV',hx⟩ := _root_.mem_nhds_iff.mp hh
  have hs : V ⊆ T.region := fun _ h => (hV h).1
  refine ⟨⟨T.coord,V,hx,hV',T.continuous.mono hs,T.inj.mono hs,g,N,A',hf,?_⟩,rfl,hs⟩
  refine ⟨fun i v hv hu => T.compatible.regular _ _ hv (hs hu),?_,?_,?_⟩
  · intro i v hv hu
    rw [T.compatible.metric i v hv (hs hu)]
    unfold pullForm
    rw [Function.comp_apply,(hV hu).2.1]
  · exact fun _ hu hb => (T.compatible.norm _ (hs hu) hb).trans (hV hu).2.2.1.symm
  intro i v hv hu u
  rw [T.compatible.shift i v hv (hs hu),(hV hu).2.2.2]

def patchData (S : ProductMetric G) (hx : x ∈ (A.patch i).target) : LocalData S x where
  coord := (A.patch i).symm
  region := (A.patch i).target
  contains := hx
  open_region := (A.patch i).open_target
  continuous := (A.patch i).symm.continuousOn
  inj := (A.patch i).symm.injOn
  g := G.form i
  lapse := S.lapse i
  form := S.form i
  regular := by
    filter_upwards [(A.patch i).open_source.mem_nhds ((A.patch i).map_target hx)] with y hy
    exact ⟨G.smooth i _ hy,G.symm i _ hy,G.pos i _ hy,S.smooth i _ hy,
      (S.vacuum i _ hy).lapse,S.smooth_form hy⟩
  compatible := by
    refine ⟨fun j v hv hu => LocalChart.change (show v ∈ A.overlap j i from ⟨hv,hu⟩),?_,?_,?_⟩
    · intro j v hv hu
      exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w =>
        G.change j i _ ⟨hv,hu⟩ u w
    · intro y hy _
      exact congrArg S.norm ((A.patch i).right_inv hy).symm
    exact fun j _ hv hu => S.change j i _ ⟨hv,hu⟩

lemma patch_model_exists (S : ProductMetric G) (hx : x ∈ (A.patch i).target) :
    ∃ M : Model S x, M.coord = (A.patch i).symm ∧ M.region ⊆ (A.patch i).target :=
  (patchData S hx).extend

lemma model_exists (h : SmoothBoundary S) (x : X) : Nonempty (Model S x) := by
  by_cases hx : x ∈ A.boundary
  · obtain ⟨T⟩ := h _ hx
    obtain ⟨M,_⟩ := T.extend
    exact ⟨M⟩
  obtain ⟨i,hi⟩ := A.cover _ hx
  obtain ⟨M,_⟩ := patch_model_exists S hi
  exact ⟨M⟩

lemma Model.patch_eq (M : Model S x) (he : M.coord = (A.patch i).symm)
    (hv : v ∈ (A.patch i).source) (hy : A.patch i v ∈ M.region) :
    G.form i v = M.g v ∧ S.lapse i v = M.lapse v ∧ S.form i v = M.form v := by
  have hf : M.coord ∘ A.patch i =ᶠ[𝓝 v] id := by
    filter_upwards [(A.patch i).open_source.mem_nhds hv] with z hz
    rw [he,Function.comp_apply,(A.patch i).left_inv hz,id_eq]
  have hv' : M.coord (A.patch i v) = v := hf.self_of_nhds
  have hd : fderiv ℝ (M.coord ∘ A.patch i) v = ContinuousLinearMap.id ℝ E3 :=
    hf.fderiv_eq.trans fderiv_id
  refine ⟨?_,?_,?_⟩
  · rw [M.compatible.metric _ _ hv hy]
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
    rw [pullForm_apply,hd,Function.comp_apply,hv']
    rfl
  · exact (M.compatible.norm _ hy (A.interior _ ((A.patch i).map_source hv))).trans
      (congrArg M.lapse hv')
  refine ContinuousLinearMap.ext fun u => ?_
  rw [M.compatible.shift i _ hv hy,hd,hv']
  rfl

lemma Model.patch_near (M : Model S x) (he : M.coord = (A.patch i).symm)
    (hv : v ∈ (A.patch i).source) (hy : A.patch i v ∈ M.region) :
    ∀ᶠ y in 𝓝 v, G.form i y = M.g y ∧ S.lapse i y = M.lapse y ∧ S.form i y = M.form y := by
  filter_upwards [(A.patch i).open_source.mem_nhds hv,
    (A.patch i).continuousAt hv (M.open_region.mem_nhds hy)] with z hz hz'
  exact M.patch_eq he hz hz'

end StationaryEnds.Completeness.Full
