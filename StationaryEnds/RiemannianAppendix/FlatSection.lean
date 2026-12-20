module

public import StationaryEnds.RiemannianAppendix.FlatAtlasPatch

/-!
# A single Euclidean development of the limiting annulus

The covering of germs gives a local isometry through the chosen
point. If a pair of distinct points had the same image, the chart
rotations would give a nonidentity rotation preserving the whole map.
Every such rotation has a fixed unit vector, contradicting local
injectivity there.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas

open Set Filter Topology Metric

variable {Z : Type} [MetricSpace Z] {s : Z → ℝ} {A : FlatAtlas s}
  {f : E3 → Z} {x : E3}

theorem Develops.local_inj (h : A.Develops f x) :
    ∃ V ∈ 𝓝 x, InjOn f V := by
  obtain ⟨_,z,_,Q,_,hh⟩ := h
  refine ⟨_,hh,?_⟩
  intro v hv w hw he
  apply Q.injective
  exact (A.chart z).symm.injOn hv.2 hw.2 (hv.1.symm.trans (he.trans hw.1))

theorem rotation_trivial (hf : ∀ x ∈ model, A.Develops f x)
    {R : Ortho3} (hR : 0 < (asCLM R).det) (hx : x ∈ model) (he : f =ᶠ[𝓝 x] f ∘ R) :
    R = LinearIsometryEquiv.refl ℝ E3 := by
  obtain ⟨u,hu,hu'⟩ := fixed_vector hR
  have hm : u ∈ model := by change ‖u‖ ∈ band; rw [hu]; exact band_one
  have hr (v) (hv : v ∈ model) : A.Develops (f ∘ R) v :=
    (hf (R v) (by change ‖R v‖ ∈ band; rw [R.norm_map]; exact hv)).rotate hR rfl
  have he' := continue_on Radial.connected.isPreconnected hf hr hx he hm
  obtain ⟨V,hV,hv⟩ := (hf _ hm).local_inj
  have ht : Tendsto R (𝓝 u) (𝓝 u) := by simpa only [hu'] using R.continuous.tendsto u
  apply rotation_unique (x := u)
  filter_upwards [he',ht hV,hV] with z hz hz' hz''
  exact hv hz' hz'' hz.symm

theorem injective (hf : ∀ x ∈ model, A.Develops f x) : InjOn f model := by
  intro x hx y hy he
  obtain ⟨P,hP,hp⟩ := (hf x hx).at_value
  have hz := (hf x hx).in_band
  obtain ⟨Q,hQ,hq⟩ := (hf y hy).recenter hz (by rw [←he]; exact A.center _ hz)
  have hx' := hp.self_of_nhds
  have hy' := hq.self_of_nhds
  have hh : P x = Q y := (A.chart (f x)).symm.injOn hx'.2 hy'.2
    (hx'.1.symm.trans (he.trans hy'.1))
  let R := P.trans Q.symm
  have hxy : R x = y := by simp [R,hh]
  have ht : Tendsto R (𝓝 x) (𝓝 y) := by simpa only [hxy] using R.continuous.tendsto x
  have hr : f =ᶠ[𝓝 x] f ∘ R := by
    filter_upwards [hp,ht.eventually hq] with z hz hz'
    exact hz.1.trans ((congrArg (A.chart (f x)).symm
      (Q.apply_symm_apply (P z)).symm).trans hz'.1.symm)
  have ht' : R = LinearIsometryEquiv.refl ℝ E3 :=
    rotation_trivial hf (positive_comp hP (positive_inverse hQ)) hx hr
  rwa [ht'] at hxy

theorem of_lift {L : E3 → Point A} (hL : ContinuousOn L model)
    (he : ∀ y ∈ model, (L y).base = y) (hx : x ∈ model) :
    A.Develops (Point.value ∘ L) x := by
  obtain ⟨g,hg⟩ := (L x).representative
  have hd := (L x).develops hg
  rw [he x hx] at hd
  apply hd.congr
  have hm : L x ∈ Point.graph A g model := ⟨by rwa [he x hx],hg⟩
  have hc := hL.continuousAt (model_open.mem_nhds hx)
  filter_upwards [hc.preimage_mem_nhds ((Point.graph_open A g model_open).mem_nhds hm),
    model_open.mem_nhds hx] with y hy hy'
  rw [Function.comp_apply,(L y).value_eq hy.2,he y hy']

variable (A) [CompactSpace Z]

theorem section_exists (hs : Continuous s) (z₀ : Z) (hz₀ : s z₀ = 1) :
    ∃ e : E3 → Z, InjOn e {x | ‖x‖ ∈ band} ∧ z₀ ∈ e '' {x | ‖x‖ ∈ band} ∧
      ∀ x : E3, ‖x‖ ∈ band → s (e x) = ‖x‖ ∧
        ∃ Q : Ortho3, ∀ᶠ y in 𝓝 x, e y = (A.chart (e x)).symm (Q y) ∧
          Q y ∈ (A.chart (e x)).target := by
  have hz : s z₀ ∈ band := hz₀.symm ▸ band_one
  have hsrc := A.center z₀ hz
  let x₀ := A.chart z₀ z₀
  have hx : x₀ ∈ model := by
    change ‖A.chart z₀ z₀‖ ∈ band
    rwa [A.radius z₀ hz _ hsrc]
  have hd : A.Develops (A.chart z₀).symm x₀ := by
    refine ⟨hx,z₀,hz,LinearIsometryEquiv.refl ℝ E3,positive_id,?_⟩
    filter_upwards [(A.chart z₀).open_target.mem_nhds ((A.chart z₀).map_source hsrc)]
      with y hy
    exact ⟨rfl,hy⟩
  let a := Point.of hd
  obtain ⟨L,hL,h₀,he⟩ := Radial.lift_annulus (A.covering hs) (show a.base ∈ model from hx)
  have hf (x) (hx : x ∈ model) := of_lift hL he hx
  refine ⟨Point.value ∘ L,injective hf,⟨x₀,hx,?_⟩,fun x hx => ?_⟩
  · change (L a.base).value = z₀
    rw [h₀,a.value_eq (Point.of_mem hd)]
    exact (A.chart z₀).left_inv hsrc
  obtain ⟨Q,_,hQ⟩ := (hf x hx).at_value
  exact ⟨(hf x hx).radius,Q,hQ⟩

end StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas
