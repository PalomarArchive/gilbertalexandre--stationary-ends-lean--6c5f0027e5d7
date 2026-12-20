module

public import StationaryEnds.RiemannianAppendix.FlatRotation

/-!
# Continuation of radial isometry charts

Local inverse branches can always be written in a chart centered at
their value. On a connected open set, two such developments that agree
as germs anywhere agree everywhere.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas

open Set Filter Topology Metric

variable {Z : Type} [MetricSpace Z] {s : Z → ℝ} (A : FlatAtlas s)
  {f g : E3 → Z} {x : E3}

def Develops (f : E3 → Z) (x : E3) : Prop :=
  x ∈ model ∧ ∃ z, s z ∈ band ∧ ∃ Q : Ortho3, 0 < (asCLM Q).det ∧
    ∀ᶠ y in 𝓝 x, f y = (A.chart z).symm (Q y) ∧ Q y ∈ (A.chart z).target

variable {A}

theorem Develops.congr (h : A.Develops f x) (he : f =ᶠ[𝓝 x] g) : A.Develops g x := by
  obtain ⟨hx,z,hz,Q,hQ,hh⟩ := h
  refine ⟨hx,z,hz,Q,hQ,?_⟩
  filter_upwards [hh,he] with y hy ht
  exact ⟨ht.symm.trans hy.1,hy.2⟩

theorem Develops.continuous (h : A.Develops f x) : ContinuousAt f x := by
  obtain ⟨_,z,_,Q,_,hh⟩ := h
  have ht := hh.self_of_nhds.2
  exact ((A.chart z).continuousAt_symm ht |>.comp Q.continuous.continuousAt).congr
    (hh.mono fun _ hy => hy.1.symm)

theorem Develops.radius (h : A.Develops f x) : s (f x) = ‖x‖ := by
  obtain ⟨_,z,hz,Q,_,hh⟩ := h
  obtain ⟨he,ht⟩ := hh.self_of_nhds
  rw [he,←A.radius z hz _ ((A.chart z).map_target ht),(A.chart z).right_inv ht,Q.norm_map]

theorem Develops.in_band (h : A.Develops f x) : s (f x) ∈ band :=
  h.radius.symm ▸ h.1

theorem Develops.recenter (h : A.Develops f x) {w : Z}
    (hw : s w ∈ band) (hw' : f x ∈ (A.chart w).source) :
    ∃ Q : Ortho3, 0 < (asCLM Q).det ∧
      ∀ᶠ y in 𝓝 x, f y = (A.chart w).symm (Q y) ∧ Q y ∈ (A.chart w).target := by
  have hc := h.continuous
  obtain ⟨_,z,hz,P,hP,hh⟩ := h
  have hx := hh.self_of_nhds
  have h₁ : f x ∈ (A.chart z).source := hx.1.symm ▸ (A.chart z).map_target hx.2
  obtain ⟨Q,hQ,he⟩ := A.rotation w z hw hz (f x) ⟨hw',h₁⟩
  refine ⟨P.trans Q,positive_comp hP hQ,?_⟩
  filter_upwards [hh,hc.tendsto.eventually he,
    hc.preimage_mem_nhds ((A.chart w).open_source.mem_nhds hw')] with y hy hy' hy''
  have h₂ : A.chart z (f y) = P y := by rw [hy.1,(A.chart z).right_inv hy.2]
  rw [LinearIsometryEquiv.trans_apply,←h₂,←hy']
  exact ⟨((A.chart w).left_inv hy'').symm,(A.chart w).map_source hy''⟩

theorem Develops.at_value (h : A.Develops f x) :
    ∃ Q : Ortho3, 0 < (asCLM Q).det ∧ ∀ᶠ y in 𝓝 x,
      f y = (A.chart (f x)).symm (Q y) ∧ Q y ∈ (A.chart (f x)).target :=
  h.recenter h.in_band (A.center _ h.in_band)

theorem Develops.rotate (h : A.Develops f x) {P : Ortho3} {y : E3}
    (hP : 0 < (asCLM P).det) (hy : P y = x) : A.Develops (f ∘ P) y := by
  subst x
  obtain ⟨hx,z,hz,Q,hQ,hh⟩ := h
  refine ⟨?_,z,hz,P.trans Q,positive_comp hP hQ,(P.continuous.tendsto y).eventually hh⟩
  change ‖P y‖ ∈ band at hx
  rwa [P.norm_map] at hx

theorem germ_equivalence (hf : A.Develops f x) (hg : A.Develops g x) :
    ∀ᶠ y in 𝓝 x, (f =ᶠ[𝓝 x] g ↔ f =ᶠ[𝓝 y] g) := by
  by_cases he : f x = g x
  · obtain ⟨P,_,hp⟩ := hf.at_value
    obtain ⟨Q,_,hq⟩ := hg.recenter hf.in_band (by rw [←he]; exact A.center _ hf.in_band)
    have aux {t : E3}
        (h₁ : ∀ᶠ y in 𝓝 t, f y = (A.chart (f x)).symm (P y) ∧ P y ∈ (A.chart (f x)).target)
        (h₂ : ∀ᶠ y in 𝓝 t, g y = (A.chart (f x)).symm (Q y) ∧ Q y ∈ (A.chart (f x)).target) :
        f =ᶠ[𝓝 t] g ↔ P = Q := by
      constructor
      · intro hu
        apply rotation_unique (x := t)
        filter_upwards [h₁,h₂,hu] with y ht hv htv
        exact (A.chart (f x)).symm.injOn ht.2 hv.2 (ht.1.symm.trans (htv.trans hv.1))
      rintro rfl
      exact (h₁.and h₂).mono fun _ h => h.1.1.trans h.2.1.symm
    filter_upwards [hp.eventually_nhds,hq.eventually_nhds] with y hy hz
    exact (aux hp hq).trans (aux hy hz).symm
  have hn := hf.continuous.dist hg.continuous
  filter_upwards [hn (lt_mem_nhds (dist_pos.mpr he))] with y hy
  exact iff_of_false (fun h => he h.self_of_nhds)
    (fun h => (dist_pos.mp hy) h.self_of_nhds)

theorem continue_on {U : Set E3} (hc : IsPreconnected U)
    (hf : ∀ y ∈ U, A.Develops f y) (hg : ∀ y ∈ U, A.Develops g y)
    (hx : x ∈ U) (h : f =ᶠ[𝓝 x] g) {y : E3} (hy : y ∈ U) :
    f =ᶠ[𝓝 y] g := by
  refine (hc.induction₂ (fun z w => f =ᶠ[𝓝 z] g ↔ f =ᶠ[𝓝 w] g)
    (fun z hz => eventually_nhdsWithin_of_eventually_nhds (germ_equivalence (hf z hz) (hg z hz)))
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hx hy).mp h

end StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas
