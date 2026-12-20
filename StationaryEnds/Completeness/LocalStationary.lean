module

public import StationaryEnds.Completeness.PreservingTube
public import StationaryEnds.Completion.IntrinsicVacuum
public import StationaryEnds.Completion.StationaryChange

/-!
# Local stationary equations without a global twist assumption

On a small coordinate ball, the spacetime vacuum identities make
the twist one-form closed. A local primitive provides the stationary
equations. Neither simple connectivity of the end nor a globally
chosen twist potential is needed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst
variable {V W : E3 → ℝ} {Q : MetricField} {α : Coords → Coords}

open StationaryEnds.Punctured (shiftOf basis_ext)
open Elliptic

lemma local_twist (h : ∀ᶠ y in 𝓝 v, RawVacuumAt Q V α y) :
    ∃ p : E3 → ℝ, ∀ᶠ y in 𝓝 v, HasFDerivAt p (shiftOf (RawVacuumAt.twist Q V α) y) y := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp (eventually_eventually_nhds.mpr h)
  let β := shiftOf (RawVacuumAt.twist Q V α)
  have hd (y : E3) (hy : y ∈ ball v r) : DifferentiableAt ℝ β y :=
    (hs (mem_ball.mp hy)).self_of_nhds.twist_finite.differentiableAt (by norm_num)
  have hb : Exterior.Closed β (ball v r) := by
    refine ⟨fun y hy => (hd y hy).differentiableWithinAt,?_⟩
    intro y hy
    refine basis_ext (A := fderiv ℝ β y) (B := (fderiv ℝ β y).flip) fun i j => ?_
    exact ((form_derivative (hd y hy) i j).trans (RawVacuumAt.closed (hs (mem_ball.mp hy)) i j)).trans
      (form_derivative (hd y hy) j i).symm
  obtain ⟨p,hp⟩ := hb.primitive isOpen_ball (convex_ball v r) (Subset.refl _)
  exact ⟨p,(eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono hp⟩

lemma local_stationary (h : ∀ᶠ y in 𝓝 v, RawVacuumAt Q V α y)
    (hh : ∀ᶠ y in 𝓝 v, ∀ i j, ContDiffAt ℝ ∞ (fun z => Q z i j) y) :
    ∃ W : E3 → ℝ, ∀ᶠ y in 𝓝 v, StationaryAt Q V W y := by
  obtain ⟨p,hp⟩ := local_twist h
  have he := h.and (eventually_eventually_nhds.mpr hp)
  have hv : ∀ᶠ y in 𝓝 v, VacuumAt Q V (-p) α y :=
    he.mono fun _ hy => hy.1.vacuum_of_primitive hy.2
  refine ⟨-p,?_⟩
  filter_upwards [he,hh,eventually_eventually_nhds.mpr hv] with y hy hh' hv'
  exact ⟨hy.1.positive,hy.1.lapse,hy.1.norm,(hy.1.smooth_of_primitive hh' hy.2).neg,
    VacuumAt.orbit hv'⟩

variable {f : E3 → E3} {g' : E3 → Bil3}

lemma pull_stationary (C : MetricConnection g)
    (hf : LocalChart f v) (he : g =ᶠ[𝓝 v] pullForm g' f)
    (hs : ContDiffAt ℝ ∞ g' (f v)) (ho : ∀ᶠ y in 𝓝 (f v), StationaryAt (chartMetric g') V W y) :
    StationaryAt (chartMetric g) (V ∘ f) (W ∘ f) v := by
  have hp : ∀ᶠ z in 𝓝 (vec v), (inCoords (chartMetric g) z).PosDef :=
    Eventually.of_forall fun z => C.chart_positive (coordMap z)
  have hm : pullMetric (ADM.inCoords f) (inCoords (chartMetric g')) =ᶠ[𝓝 (vec v)]
      inCoords (chartMetric g) := by
    filter_upwards [coordMap.continuous.continuousAt.eventually (hf.smooth.and he)] with z hz
    refine ADM.pullMetric_coords (F := f) (hz.1.differentiableAt (by simp)) ?_
    intro u w
    change physicalForm (chartMetric g) (coordMap z) u w =
      physicalForm (chartMetric g') (f (coordMap z)) (fderiv ℝ f (coordMap z) u)
        (fderiv ℝ f (coordMap z) w)
    rw [chartMetric_field,chartMetric_field,hz.2]
    rfl
  have hr := metricC3_inCoords (G := chartMetric g') (I := fun x => (chartMetric g' x)⁻¹)
    (z := ADM.inCoords f (vec v))
    (fun i j => ((hs.clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le (by simp))
    (ho.mono fun _ h => Matrix.mul_nonsing_inv _ h.positive.det_pos.ne'.isUnit)
    (ho.mono fun _ h => h.positive.isHermitian)
  have h := ho.self_of_nhds
  refine ⟨C.chart_positive v,h.lapse,h.norm.comp _ hf.at_point,h.potential.comp _ hf.at_point,?_⟩
  exact StationaryAt.pull_literal (V := inCoords V) (W := inCoords W) h.orbit hr
    ((h.norm.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp
      (ADM.inCoords f (vec v)) coordMap.contDiff.contDiffAt)
    ((h.potential.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp
      (ADM.inCoords f (vec v)) coordMap.contDiff.contDiffAt)
    (ADM.smooth_inCoords (hf.at_point.of_le (by simp))) hm hp

lemma pull_stationary_near (C : MetricConnection g)
    (hf : LocalChart f v) (he : g =ᶠ[𝓝 v] pullForm g' f)
    (hs : ∀ᶠ y in 𝓝 (f v), ContDiffAt ℝ ∞ g' y)
    (ho : ∀ᶠ y in 𝓝 (f v), StationaryAt (chartMetric g') V W y) :
    ∀ᶠ z in 𝓝 v, StationaryAt (chartMetric g) (V ∘ f) (W ∘ f) z := by
  filter_upwards [hf.nearby,eventually_eventually_nhds.mpr he,
    hf.at_point.continuousAt.eventually hs,
    hf.at_point.continuousAt.eventually (eventually_eventually_nhds.mpr ho)] with z h₁ h₂ h₃ h₄
  exact pull_stationary C h₁ h₂ h₃ h₄

def SmoothScalar (A : Atlas I X) (V : X → ℝ) :=
  ∀ i, ∀ z ∈ (A.patch i).source, ContDiffAt ℝ ∞ (V ∘ A.patch i) z

structure VacuumTail (G : Riemannian A) (D : Core A) (V : X → ℝ) : Prop where
  smooth : SmoothScalar A V
  positive : ∀ x ∉ A.boundary, 0 < V x
  raw : ∀ i, ∀ z ∈ (A.patch i).source, A.patch i z ∉ D.carrier →
    ∃ α : Coords → Coords, ∀ᶠ w in 𝓝 z, RawVacuumAt (chartMetric (G.form i)) (V ∘ A.patch i) α w

variable {D : Core A} {N : X → ℝ}

lemma VacuumTail.in_model (h : VacuumTail G D N) (C : MetricConnection g)
    (hm : Matches G F g v) (hv : F v ∉ D.carrier) :
    ∃ V W : E3 → ℝ, V =ᶠ[𝓝 v] N ∘ F ∧ ∀ᶠ y in 𝓝 v, StationaryAt (chartMetric g) V W y := by
  obtain ⟨i,hi⟩ := A.cover _ hm.chart.interior
  let e := A.patch i
  let f := e.symm ∘ F
  have hf : LocalChart f v := hm.chart.in_chart hi
  obtain ⟨α,hα⟩ := h.raw i _ (e.map_target hi) (by rwa [e.right_inv hi])
  have hs : ∀ᶠ y in 𝓝 (f v), ContDiffAt ℝ ∞ (G.form i) y :=
    (eventually_mem_set.mpr (e.open_source.mem_nhds (e.map_target hi))).mono (G.smooth i)
  obtain ⟨W,hW⟩ := local_stationary hα (hs.mono fun _ h i j =>
    (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  refine ⟨_,_,?_,pull_stationary_near C hf (hm.patch hi) hs hW⟩
  filter_upwards [hm.chart.continuous (e.open_target.mem_nhds hi)] with z hz
  exact congrArg N (e.right_inv hz)

def lapseLog (N : X → ℝ) (x : X) := Real.log (N x)/2

omit [TopologicalSpace X] in
lemma lapseLog_eq (he : V =ᶠ[𝓝 v] N ∘ F) :
    lapseLog N ∘ F =ᶠ[𝓝 v] logLapse V := by
  filter_upwards [he] with z hz
  exact congrArg (fun a => Real.log a/2) hz.symm

lemma VacuumTail.ricci (h : VacuumTail G D N) (C : MetricConnection g)
    (hm : Matches G F g v) (hv : F v ∉ D.carrier) :
    ContDiffAt ℝ ∞ (lapseLog N ∘ F) v ∧
      ∀ u, 2 * (fderiv ℝ (lapseLog N ∘ F) v u)^2 ≤ C.ricci v u := by
  obtain ⟨_,_,he,hs⟩ := h.in_model C hm hv
  have hs := hs.self_of_nhds
  exact ⟨(logLapse_smooth hs.norm hs.lapse).congr_of_eventuallyEq (lapseLog_eq he),
    fun u => by rw [(lapseLog_eq he).fderiv_eq]; exact C.ricci_bound hs u⟩

structure RicciTail (G : Riemannian A) (D : Core A) (L : X → ℝ) : Prop where
  smooth : SmoothScalar A L
  ricci : ∀ {g : E3 → Bil3} {F : E3 → X} {v : E3} (C : MetricConnection g),
    Matches G F g v → F v ∉ D.carrier → ContDiffAt ℝ ∞ (L ∘ F) v ∧
      ∀ u, 2 * (fderiv ℝ (L ∘ F) v u)^2 ≤ C.ricci v u

lemma VacuumTail.control (h : VacuumTail G D N) : RicciTail G D (lapseLog N) := by
  refine ⟨?_,fun C hm hv => h.ricci C hm hv⟩
  intro i z hz
  exact logLapse_smooth (h.smooth i z hz) (h.positive _ (A.interior i ((A.patch i).map_source hz)))

variable [T2Space X] [PreconnectedSpace X] {p : ℝ → Point G D} {L : X → ℝ}

theorem RicciTail.log_bound (h : RicciTail G D L) (ha : 0 < a) (hab : a ≤ b)
    (hp : UnitArc p (Icc (a/2) (2*b))) (hn : ∀ t ∈ Icc (a/2) (2*b), p t ≠ base G D) :
    |L (p b).val - L (p a).val| ≤ log (b/a)/2 + 3 := by
  obtain ⟨F,g,C,H⟩ := hp.minimizing_tube (by linarith) hn
  have hr (t : ℝ) (ht : t ∈ Icc (a/2) (2*b)) := h.ricci C (H.agreement t ht) (H.away ht)
  have hl := Completeness.log_bound (ℓ := L ∘ F) (Geometry.physical C) ha hab H.geodesic H.minimal
    (fun _ ht => (hr _ ht).1) (fun _ ht => (hr _ ht).2 _)
  rwa [Function.comp_apply,Function.comp_apply,H.central b ⟨by linarith,by linarith⟩,
    H.central a ⟨by linarith,by linarith⟩] at hl

end StationaryEnds.Completeness.Full
