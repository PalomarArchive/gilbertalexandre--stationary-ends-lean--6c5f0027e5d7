module

public import StationaryEnds.Completeness.LocalStationary

/-!
# The Ernst energy on overlaps

Two coordinate descriptions of the same physical point may have
different locally chosen twist potentials. Their energies are equal:
the orbit equations identify each with the trace of Ricci, and that
trace is unchanged under a smooth metric pullback.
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

open Coupled Coupled.Ernst
variable {V W : E3 → ℝ} {Q : MetricField} {α : Coords → Coords}

variable {H : E3 → X} {g' : E3 → Bil3} {C' : MetricConnection g'} {f : E3 → E3}

lemma matches_transition (h : Matches G F g v) (k : Matches G H g' w) (he : F v = H w) :
    ∃ f : E3 → E3, LocalChart f v ∧ f v = w ∧ H ∘ f =ᶠ[𝓝 v] F ∧
      g =ᶠ[𝓝 v] pullForm g' f := by
  obtain ⟨b,hb,_,_,hh,hl⟩ := k.chart.inverse
  let f := b ∘ F
  have hf : LocalChart f v := hl h.chart he
  have hf' : f v = w := (congrArg b he).trans hb
  have hF : Tendsto F (𝓝 v) (𝓝 (H w)) := by rw [← he]; exact h.chart.continuous
  have h₁ : H ∘ f =ᶠ[𝓝 v] F := hh.comp_tendsto hF
  refine ⟨f,hf,hf',h₁,?_⟩
  obtain ⟨i,hi⟩ := A.cover _ k.chart.interior
  have hp : F v ∈ (A.patch i).target := by rwa [he]
  have hu : Tendsto f (𝓝 v) (𝓝 w) := by simpa only [hf'] using hf.at_point.continuousAt.tendsto
  let l := (A.patch i).symm ∘ H
  let j := (A.patch i).symm ∘ F
  have h₂ : j =ᶠ[𝓝 v] l ∘ f := h₁.symm.fun_comp (A.patch i).symm
  filter_upwards [h.patch hp,hu.eventually (k.patch hi),hf.smooth,
    hu.eventually (k.chart.in_chart hi).smooth,eventually_eventually_nhds.mpr h₂] with z hz hz' hs hs' hh
  change j =ᶠ[𝓝 z] l ∘ f at hh
  have hd := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hs'.differentiableAt (by simp)) (hs.differentiableAt (by simp))] at hd
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun y => ?_
  rw [hz,pullForm_apply,pullForm_apply,hz',pullForm_apply]
  change G.form i (j z) (fderiv ℝ j z u) (fderiv ℝ j z y) = _
  rw [hd,hh.self_of_nhds]
  rfl

lemma energy_trace (C : MetricConnection g) (h : StationaryAt (chartMetric g) V W v)
    {B : Frame} (hb : OrthonormalAt (g v) B) :
    C.ernstEnergy V W v = ∑ i, C.ricci v (B (axes i)) := by
  rw [ernstEnergy,C.gradientSq_frame _ _ hb,C.gradientSq_frame _ _ hb,
    ← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (C.ricci_orbit h _).symm

lemma model_energy (C : MetricConnection g) (C' : MetricConnection g')
    {V' W' : E3 → ℝ} (hf : LocalChart f v) (hg : g =ᶠ[𝓝 v] pullForm g' f)
    (h : StationaryAt (chartMetric g) V W v)
    (h' : ∀ᶠ z in 𝓝 (f v), StationaryAt (chartMetric g') V' W' z) :
    C.ernstEnergy V W v = C'.ernstEnergy V' W' (f v) := by
  obtain ⟨B,hB⟩ := C.exists_orthonormal v
  have hB' : OrthonormalAt (g' (f v)) ((fderiv ℝ f v).comp B) := by
    unfold OrthonormalAt
    rw [← hB]
    rw [hg.self_of_nhds]
    rfl
  have hp := pull_stationary C hf hg C'.smooth.contDiffAt h'
  rw [energy_trace C h hB,energy_trace C' h'.self_of_nhds hB']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.ricci_orbit hp,C'.ricci_orbit h'.self_of_nhds,
    fderiv_comp _ (h'.self_of_nhds.norm.differentiableAt (by simp)) (hf.at_point.differentiableAt (by simp)),
    fderiv_comp _ (h'.self_of_nhds.potential.differentiableAt (by simp))
      (hf.at_point.differentiableAt (by simp))]
  rfl

def RealizesEnergy (G : Riemannian A) (x : X) (e : ℝ) : Prop :=
  ∃ (F : E3 → X) (g : E3 → Bil3) (C : MetricConnection g) (v : E3) (V W : E3 → ℝ),
    F v = x ∧ Matches G F g v ∧
    (∀ᶠ y in 𝓝 v, StationaryAt (chartMetric g) V W y) ∧ C.ernstEnergy V W v = e

lemma RealizesEnergy.unique (h : RealizesEnergy G x s) (k : RealizesEnergy G x t) : s = t := by
  obtain ⟨F,g,C,v,V,W,rfl,hF,hv,rfl⟩ := h
  obtain ⟨H,g',C',w,V',W',he,hH,hw,rfl⟩ := k
  obtain ⟨f,hf,rfl,_,hg⟩ := matches_transition hF hH he.symm
  exact model_energy C C' hf hg hv.self_of_nhds hw

def energy (G : Riemannian A) (x : X) : ℝ :=
  open scoped Classical in
  if h : ∃ e, RealizesEnergy G x e then h.choose else 0

lemma RealizesEnergy.value (h : RealizesEnergy G x s) : energy G x = s := by
  have hs : ∃ e, RealizesEnergy G x e := ⟨s,h⟩
  rw [energy,dite_eq_left hs]
  exact hs.choose_spec.unique h

variable {D : Core A} {N : X → ℝ}

lemma VacuumTail.energy_near (h : VacuumTail G D N) (C : MetricConnection g)
    (hm : Matches G F g v) (hv : F v ∉ D.carrier) :
    ∃ V W : E3 → ℝ, V =ᶠ[𝓝 v] N ∘ F ∧ (∀ᶠ y in 𝓝 v, StationaryAt (chartMetric g) V W y) ∧
      energy G ∘ F =ᶠ[𝓝 v] C.ernstEnergy V W := by
  obtain ⟨V,W,he,hs⟩ := h.in_model C hm hv
  refine ⟨V,W,he,hs,?_⟩
  filter_upwards [hm.nearby,eventually_eventually_nhds.mpr hs] with z hz h'
  exact RealizesEnergy.value ⟨F,g,C,z,V,W,rfl,hz,h',rfl⟩

lemma id_chart (v : E3) : LocalChart id v :=
  ⟨Eventually.of_forall fun _ => contDiffAt_id,⟨ContinuousLinearEquiv.refl ℝ E3,
    (fderiv_id (𝕜 := ℝ) (x := v)).symm⟩⟩

lemma patch_coordinates (hv : v ∈ (A.patch i).source) : Coordinates A (A.patch i) v :=
  ⟨i,id,id_chart v,hv,EventuallyEq.rfl⟩

lemma patch_model (G : Riemannian A) (hv : v ∈ (A.patch i).source) :
    ∃ (g : E3 → Bil3) (_ : MetricConnection g), Matches G (A.patch i) g v := by
  obtain ⟨g,C,_,h⟩ := extend_chart G isCompact_singleton
    (fun _ hy => patch_coordinates (A := A) (i := i) (show _ ∈ (A.patch i).source from
      (show _ = v from hy) ▸ hv))
  exact ⟨g,C,h _ rfl⟩

lemma VacuumTail.energy_continuous (h : VacuumTail G D N) (hx : x ∉ D.carrier) :
    ContinuousAt (energy G) x := by
  obtain ⟨i,hi⟩ := A.cover _ (D.outside hx)
  let e := A.patch i
  obtain ⟨g,C,hg⟩ := patch_model G (e.map_target hi)
  obtain ⟨V,W,_,hs,he⟩ := h.energy_near C hg (by rwa [e.right_inv hi])
  have hh := hs.self_of_nhds
  have hc := (C.ernstEnergy_smooth hh.norm hh.potential hh.lapse).congr_of_eventuallyEq he
  refine (hc.continuousAt.comp (e.continuousAt_symm hi)).congr ?_
  filter_upwards [e.open_target.mem_nhds hi] with y hy
  exact congrArg (energy G) (e.right_inv hy)

end StationaryEnds.Completeness.Full
