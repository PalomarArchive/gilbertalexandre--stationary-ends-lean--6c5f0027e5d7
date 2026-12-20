module

public import StationaryEnds.CompletionFrames
public import StationaryEnds.Completion.CompactAdapter
public import StationaryEnds.CompactNormal

/-!
# Physical stationary ends and analytic conformal completions

The spacetime metric uses the independently supplied lapse, shift and
orbit metric. Inverting the Hansen identities reconstructs these same
fields on the punctured germ. No differentiability of the lapse, twist
potential or orbit metric is imposed separately.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- On the positive sheet the two Hansen potentials determine both
the lapse and the twist potential. -/
theorem ernst_of_hansen {V W M J : ℝ} (hv : 0 < V)
    (hm : M = (1 - V ^ 2 - W ^ 2) / (4 * V)) (hj : J = W / (2 * V)) :
    ernstV M J = V ∧ ernstOmega M J = W := by
  have hχ : ernstChi M J = (1 + V^2 + W^2) / (4 * V) := by
    apply (sq_eq_sq₀ (ernstChi_pos M J).le (by positivity)).mp
    rw [ernstChi_sq, hm, hj]
    field_simp
    ring
  have h : ernstV M J = V := by
    apply inv_injective
    rw [ernstV_inv, hχ, hm]
    field_simp
    ring
  exact ⟨h, by rw [ernstOmega, h, hj]; field_simp⟩

/-- A stationary vacuum spacetime in product coordinates, with an
analytic completion on the space of time orbits. These are compact
coordinates, so the shift primitive has the compact orientation sign. -/
structure PhysicalEnd where
  V : Point → ℝ
  W : Point → ℝ
  γ : Point → Eikonal.Mat
  α : Form
  Ω : Point → ℝ
  h : Point → Eikonal.Mat
  M : Point → ℝ
  J : Point → ℝ
  chart : ChartAt Ω h
  mass : AnalyticAt ℝ M 0
  current : AnalyticAt ℝ J 0
  positive : ∀ᶠ x in puncture, 0 < V x
  metric_extension : ∀ᶠ x in puncture, h x = Ω x ^ 2 • γ x
  mass_extension : ∀ᶠ x in puncture, √(Ω x) * M x = (1 - V x ^ 2 - W x ^ 2) / (4 * V x)
  current_extension : ∀ᶠ x in puncture, √(Ω x) * J x = W x / (2 * V x)
  shift : ∀ᶠ x in puncture, ContDiffAt ℝ ∞ α x
  twist : ∀ᶠ x in puncture, ∀ i j, curl α x i j = twistComp γ (inverse γ) V W x i j
  vacuum : ∀ᶠ x in puncture, ∀ μ ν,
    ricci (stat4 V α γ) (fun p => (stat4 V α γ p)⁻¹) μ ν (slice x) = 0

namespace PhysicalEnd

variable (A : PhysicalEnd)

def metric : Spacetime := stat4 A.V A.α A.γ

def profiles := orbitFields A.Ω A.M A.J A.h

theorem recover : ∀ᶠ x in puncture, A.profiles.V x = A.V x ∧ A.profiles.W x = A.W x := by
  filter_upwards [A.positive, A.mass_extension, A.current_extension] with x hv hm hj
  exact ernst_of_hansen hv hm hj

theorem recover_metric : A.profiles.γ =ᶠ[puncture] A.γ := by
  filter_upwards [A.chart.pos, A.metric_extension] with x hp hh
  change (A.Ω x ^ 2)⁻¹ • A.h x = _
  rw [hh, inv_smul_smul₀ (pow_ne_zero _ hp.ne')]

theorem recover_inverse : A.profiles.γi =ᶠ[puncture] inverse A.γ := by
  filter_upwards [A.recover_metric, A.chart.physical] with x hγ hg
  change A.profiles.γi x = (A.γ x)⁻¹
  rw [← hγ]
  exact (Matrix.inv_eq_right_inv hg.inv.self_of_nhds).symm

theorem recover_spacetime : A.profiles.metric A.α =ᶠ[innerEnd] A.metric := by
  filter_upwards [tendsto_comap.eventually A.recover, tendsto_comap.eventually A.recover_metric]
    with p hv hγ
  rw [Fields.metric, metric, stat4, stat4, hv.1, hγ]

theorem recover_primitive : ∀ᶠ x in puncture, A.profiles.Primitive 1 A.α x := by
  filter_upwards [A.shift, A.twist, A.recover_metric, A.recover_inverse, A.recover,
    puncture_stable (A.recover.mono fun _ h => h.2)] with x hs ht hγ hi hv hw
  refine ⟨hs, fun i j => ?_⟩
  simp only [Fields.twist, twistComp, one_mul, hγ, hi, hv.1, pd_congr hw]
  exact ht i j

theorem recover_vacuum : ∀ᶠ x in puncture, ∀ μ ν, ricci (A.profiles.metric A.α)
    (fun p => (A.profiles.metric A.α p)⁻¹) μ ν (slice x) = 0 := by
  filter_upwards [A.vacuum, (slice_tendsto puncture).eventually
    (inner_stable A.recover_spacetime)] with x hv he
  intro μ ν
  have hi : (fun p => (A.profiles.metric A.α p)⁻¹) =ᶠ[𝓝 (slice x)] fun p => (A.metric p)⁻¹ :=
    he.mono fun _ h => congrArg Inv.inv h
  rw [ricci_congr he hi]
  exact hv μ ν

theorem regular : ∀ᶠ x in puncture,
    ContDiffAt ℝ ∞ A.profiles.V x ∧ ContDiffAt ℝ ∞ A.profiles.W x := by
  filter_upwards [A.chart.pos, A.chart.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    A.mass.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    A.current.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hp ho hm hj
  exact contDiffAt_ernstVf (potentials_smooth ho hm hj hp)

theorem spacetime_regular : ∀ᶠ x in puncture,
    MetricC3 (A.profiles.metric A.α) (fun p => (A.profiles.metric A.α p)⁻¹) (slice x) := by
  filter_upwards [A.chart.physical, A.shift, A.regular] with x hg hα hv
  refine Fields.metricC3 ?_ ?_ ?_ (ernstV_pos _ _)
  · rw [spat_slice]
    exact hg
  · rw [spat_slice]
    exact hα
  · rw [spat_slice]
    exact hv.1.of_le (by simp)

def ofCompact (B : Compact) : PhysicalEnd where
  V := B.fields.V
  W := B.fields.W
  γ := B.fields.γ
  α := B.α
  Ω := B.Ω
  h := B.g
  M := B.M
  J := B.J
  chart := ChartAt.ofChart B.chart
  mass := B.mass
  current := B.current
  positive := Eventually.of_forall B.positive
  metric_extension := by
    filter_upwards [B.chart.pos] with x hp
    exact (smul_inv_smul₀ (pow_ne_zero 2 hp.ne') (B.g x)).symm
  mass_extension := Eventually.of_forall fun _ => (ernst_ZM_recover _ _).symm
  current_extension := Eventually.of_forall fun _ => (ernst_ZJ_recover _ _).symm
  shift := B.primitive.mono fun _ h => h.1
  twist := by
    filter_upwards [B.primitive, B.chart.physical_c3] with x ht hg
    have hi : inverse B.fields.γ x = B.fields.γi x := inv_eq_right_inv hg.inv.self_of_nhds
    intro i j
    rw [ht.2 i j, one_mul]
    simp only [Fields.twist, twistComp, hi]
    rfl
  vacuum := B.vacuum

variable (e : Frame (A.h 0))

def frameProfiles := orbitFields (A.Ω ∘ orientSpace e.basis) (A.M ∘ orientSpace e.basis)
  (A.J ∘ orientSpace e.basis) (pullMetric (orientSpace e.basis) A.h)

theorem transport : ∀ᶠ x in puncture,
    Transport (A.frameProfiles e) A.profiles (orientSpace e.basis) 1 x := by
  filter_upwards [(A.chart.framed e).physical_c3, e.tends.eventually A.chart.physical,
    e.tends.eventually A.regular] with x hx hy hr
  refine ⟨(orient_smooth _ _).contDiffAt, ?_, hx.metricNear.inv_mul, hy.metricNear,
    rfl, EventuallyEq.rfl, hr.2.differentiableAt (by simp), ?_⟩
  · simp only [frameProfiles, profiles, orbitFields, pullMetric, confMetric, factor,
      Function.comp_apply, Matrix.mul_smul, Matrix.smul_mul]
  · rw [orient_jac, one_mul, abs_of_pos e.positive]

theorem frame_primitive : ∀ᶠ x in puncture,
    (A.frameProfiles e).Primitive 1 (pullForm (orientSpace e.basis) A.α) x := by
  filter_upwards [A.transport e, e.tends.eventually A.recover_primitive] with x ht ha
  simpa only [one_mul] using ht.primitive ha

theorem frame_rise (O : Eikonal.Mat) : orientProduct O 1 = rise (orientSpace O) := by
  funext q
  simp [orientProduct, rise]

theorem frame_pull (p : Event) :
    pullMetric (orientProduct e.basis 1) (A.profiles.metric A.α) p =
      (A.frameProfiles e).metric (pullForm (orientSpace e.basis) A.α) p := by
  rw [frame_rise]
  refine rise_metric (orient_smooth _ _).differentiableAt ?_ rfl (ernstV_pos _ _).ne' rfl
  simp only [frameProfiles, profiles, orbitFields, pullMetric, confMetric, factor,
    Function.comp_apply, Matrix.mul_smul, Matrix.smul_mul]

theorem frame_vacuum :
    let G := (A.frameProfiles e).metric (pullForm (orientSpace e.basis) A.α)
    ∀ᶠ x in puncture, ∀ i j, ricci G (fun p => (G p)⁻¹) i j (slice x) = 0 := by
  intro G
  have hs := compact_metricC3 (A.chart.framed e) (orient_analytic A.mass e.basis)
    (orient_analytic A.current e.basis) ((A.frame_primitive e).mono fun _ h => h.1)
  filter_upwards [hs, e.tends.eventually A.spacetime_regular,
    e.tends.eventually A.recover_vacuum] with x hx hy hv
  apply vacuum_pullback (F := orientProduct e.basis 1) (h := A.profiles.metric A.α) hx _
    ((orientProduct_smooth _ _ _).of_le (by simp)) (Eventually.of_forall (A.frame_pull e))
  · rw [orient_slice]
    exact hv
  · rw [orient_slice]
    exact hy

/-- The same end in coordinates given by the chosen frame. -/
def framed : Compact where
  Ω := A.Ω ∘ orientSpace e.basis
  g := pullMetric (orientSpace e.basis) A.h
  M := A.M ∘ orientSpace e.basis
  J := A.J ∘ orientSpace e.basis
  α := pullForm (orientSpace e.basis) A.α
  chart := A.chart.framed e
  mass := orient_analytic A.mass _
  current := orient_analytic A.current _
  primitive := A.frame_primitive e
  vacuum := A.frame_vacuum e

theorem frame_link : Link innerEnd innerEnd (A.framed e).metric A.metric
    (rise (orientSpace e.basis)) (rise (orientSpace e.basis⁻¹)) := by
  refine spatial_link e.tends e.returns (Eventually.of_forall e.left) (Eventually.of_forall e.right)
    (Eventually.of_forall fun x => (orient_smooth _ x).contDiffAt)
    (Eventually.of_forall fun x => (orient_smooth _ x).contDiffAt) ?_
  filter_upwards [(rise_tends e.tends).eventually A.recover_spacetime] with p hp
  have ha := A.frame_pull e p
  rw [frame_rise, pullMetric, hp] at ha
  exact ha

theorem orbit_positive : ∀ᶠ x in puncture, (A.γ x).PosDef := by
  let f := Frame.ofPositive A.chart.positive
  have hg := (A.chart.framed f).physical_posDef
  filter_upwards [f.returns.eventually hg, A.recover_metric] with x hx he
  have hin : Function.Injective f.basis⁻¹.mulVec := Function.LeftInverse.injective f.right
  have hp := hx.conjTranspose_mul_mul_same hin
  have hi : f.basis⁻¹ᵀ * (A.frameProfiles f).γ (orientSpace f.basis⁻¹ x) * f.basis⁻¹ = A.γ x := by
    rw [← he]
    simp only [frameProfiles, profiles, orbitFields, confMetric, factor, pullMetric, orient_jac,
      Function.comp_apply, f.right, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, mul_nonsing_inv _ f.unit,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ f.unit, Matrix.mul_one]
  rw [← hi, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hp

theorem lorentzian : ∀ᶠ p in innerEnd,
    IsLorentzian (A.metric p) ∧ (A.metric p).det < 0 ∧
      vector ⬝ᵥ (A.metric p *ᵥ vector) = -A.V (spat p) := by
  filter_upwards [tendsto_comap.eventually A.positive, tendsto_comap.eventually A.orbit_positive]
    with p hv hg
  exact stationaryMetric4D_lorentzian hv hg

theorem normalized : Tendsto A.V puncture (𝓝 1) ∧ Tendsto A.W puncture (𝓝 0) := by
  have ht {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) :
      Tendsto (fun x => √(A.Ω x) * f x) puncture (𝓝 0) := by
    have h := (A.chart.an.continuousAt.sqrt.mul hf.continuousAt).tendsto
    simp only [Pi.mul_apply, A.chart.value, Real.sqrt_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hv : Tendsto A.profiles.V puncture (𝓝 1) := by
    have h := (continuous_ernstV.tendsto (0, 0)).comp
      ((ht A.mass).prodMk_nhds (ht A.current))
    rw [ernstV_zero] at h
    exact h
  have hw : Tendsto A.profiles.W puncture (𝓝 0) := by
    have h := (hv.const_mul 2).mul (ht A.current)
    rw [mul_zero] at h
    exact h
  exact ⟨hv.congr' (A.recover.mono fun _ h => h.1), hw.congr' (A.recover.mono fun _ h => h.2)⟩

/-- The original physical fields inherit full smoothness away from the added point. -/
theorem smooth : ∀ᶠ x in puncture,
    ContDiffAt ℝ ∞ A.V x ∧ ContDiffAt ℝ ∞ A.W x ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun z => A.γ z i j) x := by
  have hh : ∀ᶠ x in 𝓝 0, ∀ i j, AnalyticAt ℝ (fun z => A.h z i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (A.chart.metric i j).eventually_analyticAt
  filter_upwards [A.regular, puncture_stable A.recover, puncture_stable A.recover_metric,
    hh.filter_mono nhdsWithin_le_nhds,
    A.chart.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    A.chart.pos] with x hr he hg ha ho hp
  refine ⟨hr.1.congr_of_eventuallyEq (he.mono fun _ h => h.1.symm),
    hr.2.congr_of_eventuallyEq (he.mono fun _ h => h.2.symm), fun i j => ?_⟩
  have h := ((ho.contDiffAt.pow 2).inv (pow_ne_zero _ hp.ne')).mul
    ((ha i j).contDiffAt (n := ∞))
  exact h.congr_of_eventuallyEq (hg.mono fun _ e =>
    congrArg (fun M : Eikonal.Mat => M i j) e.symm)

theorem metricC3 : ∀ᶠ p in innerEnd, MetricC3 A.metric (fun z => (A.metric z)⁻¹) p := by
  have hsymm : ∀ᶠ x in puncture, (A.γ x)ᵀ = A.γ x := A.orbit_positive.mono fun x hx =>
    (show (A.γ x)ᵀ = A.γ x from by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hx.isHermitian)
  filter_upwards [tendsto_comap.eventually (puncture_stable hsymm),
    tendsto_comap.eventually A.orbit_positive, tendsto_comap.eventually A.smooth,
    tendsto_comap.eventually A.positive, tendsto_comap.eventually A.shift] with p hs hp hd hv hα
  exact metricC3_literal (metricC3_stat4 (hd.1.of_le (by simp)) hv.ne'
    (fun i => (contDiffAt_pi.mp hα i).of_le (by simp))
    (metricC3_of_entries (G := A.γ) (fun i j => (hd.2.2 i j).of_le (by simp)) hs
      (isUnit_iff_ne_zero.mpr hp.det_pos.ne')))

end PhysicalEnd

end

end StationaryEnds.Punctured
