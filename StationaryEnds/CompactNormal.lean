module

public import StationaryEnds.KelvinProducts

/-!
# From an arbitrary analytic compact vacuum germ to a radial representative

The analytic coordinate normalization solves the radial gauge. Pulling
the given shift through the same coordinates and then through inversion
gives an isometry of product ends. The zero-origin normalization preserves
all the moments computed directly in the initial chart.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

open SectionChange Marked

open XSpace Unrestricted

variable {A : Compact} {F L : Maps} {κ : Point → ℝ} {v : Point}

theorem change_det (h : Change F L) : ∀ᶠ x in 𝓝 (0 : Point), 0 < (jacMat F x).det := by
  have hd (i j : Fin 3) : AnalyticAt ℝ (fun x => jacMat F x i j) 0 :=
    analyticAt_pd (ContDiffAt.analyticAt (contDiffAt_pi.mp h.analytic.contDiffAt i)) j
  exact (Theorem1.analyticAt_det3 hd).continuousAt.eventually
    (lt_mem_nhds (by simp [h.jacobian]))

theorem Compact.smooth (A : Compact) :
    ∀ᶠ x in puncture, ContDiffAt ℝ ∞ A.fields.V x ∧ ContDiffAt ℝ ∞ A.fields.W x := by
  filter_upwards [A.chart.pos, A.chart.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    A.mass.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    A.current.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hp ho hm hj
  apply contDiffAt_ernstVf (Y := potentials A.Ω A.M A.J)
  refine contDiffAt_pi.mpr fun i => ?_
  have hs : ContDiffAt ℝ ∞ (fun y => √(A.Ω y)) x := ho.contDiffAt.sqrt hp.ne'
  fin_cases i
  · exact hs.mul hm.contDiffAt
  · exact hs.mul hj.contDiffAt
  · exact (chi_an ho hm hj).contDiffAt.sqrt (chi_pos hp).ne'

theorem Compact.positive (A : Compact) (x) : 0 < A.fields.V x := ernstV_pos _ _

def normalized (A : Compact) (κ : Point → ℝ) (F : Maps) :=
  orbitFields radS (normalPotential A.M κ F) (normalPotential A.J κ F) (normalMetric A.g κ F)

theorem normal_transport (N : Normalization A.g A.Ω v κ F L) :
    ∀ᶠ x in puncture, Transport (normalized A κ F) A.fields F 1 x := by
  have he := N.potentials_eq A.chart A.M A.J
  have hw : (normalized A κ F).W =ᶠ[puncture] A.fields.W ∘ F := by
    filter_upwards [he] with x hx
    simp only [normalized, orbitFields, Compact.fields, Function.comp_apply, ernstOmegaf]
    rw [hx]
  filter_upwards [he, puncture_stable hw, N.physical_metric,
    N.change.punctured.eventually A.chart.physical_c3,
    N.change.punctured.eventually A.smooth, N.chart.physical_c3,
    N.change.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (change_det N.change).filter_mono nhdsWithin_le_nhds] with x hy h₁ h₂ ht h₃ hs hf hd
  refine ⟨hf.contDiffAt, h₂, hs.metricNear.inv_mul, ht.metricNear, ?_, h₁,
    h₃.2.differentiableAt (by simp), by rw [one_mul, abs_of_pos hd]⟩
  simp only [normalized, orbitFields, Compact.fields, ernstVf]
  rw [hy]

theorem normal_link (N : Normalization A.g A.Ω v κ F L) :
    Link innerEnd innerEnd ((normalized A κ F).metric (pullForm F A.α))
      A.metric (rise F) (rise L) := by
  refine spatial_link N.change.punctured N.change.symm.punctured
    (N.change.left.filter_mono nhdsWithin_le_nhds)
    (N.change.right.filter_mono nhdsWithin_le_nhds)
    ((N.change.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono
      fun _ h => h.contDiffAt)
    ((N.change.inverse_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono
      fun _ h => h.contDiffAt) ?_
  refine (tendsto_comap.eventually (normal_transport N)).mono fun p h => ?_
  exact rise_metric (h.smooth.differentiableAt (by simp)) h.metric h.lapse
    (A.positive _).ne' rfl

theorem normal_primitive (N : Normalization A.g A.Ω v κ F L) :
    ∀ᶠ x in puncture, (normalized A κ F).Primitive 1 (pullForm F A.α) x := by
  filter_upwards [normal_transport N, N.change.punctured.eventually A.primitive] with x h hx
  simpa only [one_mul] using h.primitive hx

structure Radialization (A : Compact) (v : Point) where
  κ : Point → ℝ
  F : Maps
  L : Maps
  normal : Normalization A.g A.Ω v κ F L
  rep : Representative
  metric : rep.orbit.g = normalMetric A.g κ F
  mass : rep.orbit.M = normalPotential A.M κ F
  current : rep.orbit.J = normalPotential A.J κ F
  link : Link atEnd innerEnd rep.metric A.metric
    (rise F ∘ rise kelvin) (rise kelvin ∘ rise L)

theorem Compact.radialize (A : Compact) (v : Point) : Nonempty (Radialization A v) := by
  obtain ⟨κ, F, L, N, r, hr, hsol⟩ := A.full.normal_solution v
  let P : Orbit := ⟨r, hr, _, _, _, hsol⟩
  obtain ⟨B, hb, T⟩ := exterior_of_compact P (α := pullForm F A.α) (normal_primitive N)
  exact ⟨⟨κ, F, L, N, B, by rw [hb], by rw [hb], by rw [hb],
    T.compose (normal_link N)⟩⟩

theorem Radialization.moments (D : Radialization A v) :
    D.rep.moments = (normalMoments A.g A.M D.κ D.F, normalMoments A.g A.J D.κ D.F) := by
  rw [Representative.moments, Orbit.mass, Orbit.current, D.metric, D.mass, D.current]
  rfl

theorem Radialization.fixed (D : Radialization A 0) : D.rep.moments = A.moments := by
  rw [D.moments, D.normal.fixed A.chart A.mass, D.normal.fixed A.chart A.current]
  rfl

end

end StationaryEnds.Punctured
