module

public import StationaryEnds.ProductProjection

/-!
# Marked spacetime isometries in arbitrary radial representatives

An isometry of full spacetime tails preserving the normalized time field
induces an orbit isometry. At the compact point the two markings impose
the vanishing first jet of the logarithmic multiplier and the identity
derivative in the two chosen frames. These imply exact equality of the
spatial coordinates on a smaller tail.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Set Matrix SectionChange XSpace
open scoped ContDiff

noncomputable section

theorem Orbit.radial_end (P : Orbit) :
    ADM.MetricFalloff 2 P.γ ∧ ADM.Radial P.γ ∧
      ∀ᶠ x in ADM.infinity, (P.γ (WithLp.ofLp x))ᵀ = P.γ (WithLp.ofLp x) := by
  obtain ⟨D, hM, hJ⟩ := P.construction
  obtain ⟨s, -, he⟩ := Orbit.physical_of_moments hM hJ
  obtain ⟨r, hr, hr', hnear⟩ := exists_radius D.U
  have hf := ADM.orbit_falloff (compactData_U D.small hr hr' hnear) hr' D.pos
  have hγ : ∀ᶠ x in ADM.infinity,
      undilGamma D.ρ D.U (WithLp.ofLp x) = P.γ (WithLp.ofLp x) := by
    filter_upwards [ADM.eventually_gt s] with x hx
    rw [norm_eq_eucR_ofLp] at hx
    exact (he _ hx).1
  refine ⟨⟨by norm_num, fun i j => (hf.deviation i j).congr ?_⟩, ?_, ?_⟩
  · filter_upwards [hγ] with x hx
    rw [hx]
  · filter_upwards [hγ, ADM.eventually_gt (D.ρ * (1 / 4))⁻¹] with x hx hr
    rw [← hx]
    exact ADM.orbit_radial D.small D.pos (by rwa [← norm_eq_eucR_ofLp])
  · filter_upwards [hγ] with x hx
    rw [← hx]
    exact ADM.undilGamma_symmetric D.small _ _

def invert (x : E3) : E3 := (‖x‖ ^ 2)⁻¹ • x

theorem invert_norm (x : E3) : ‖invert x‖ = ‖x‖⁻¹ := by
  rw [invert, norm_smul, Real.norm_of_nonneg (by positivity)]
  by_cases h : ‖x‖ = 0
  · simp [h]
  field_simp

theorem invert_invert (x : E3) : invert (invert x) = x := by
  by_cases h : x = 0
  · simp [h, invert]
  rw [invert, invert_norm, inv_pow, inv_inv, invert, smul_inv_smul₀ (by positivity)]

def compactMap (F : E3 → E3) (x : E3) := if x = 0 then 0 else invert (F (invert x))

theorem compact_linear {F : E3 → E3} {O : E3 →L[ℝ] E3}
    (ho : O.adjoint ∘L O = 1) (he : F =ᶠ[ADM.infinity] O) :
    compactMap F =ᶠ[𝓝 0] O := by
  obtain ⟨R, hr, he⟩ := ADM.eventually_iff.mp he
  filter_upwards [Metric.ball_mem_nhds (0 : E3) (inv_pos.mpr hr)] with x hx
  by_cases h : x = 0
  · simp [compactMap, h]
  have hy : R < ‖invert x‖ := by
    rw [invert_norm, lt_inv_comm₀ hr (norm_pos_iff.mpr h)]
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  rw [compactMap, ite_eq_right h, he _ hy]
  have hcomm (v : E3) : invert (O v) = O (invert v) := by
    rw [invert, ADM.norm_of_orthogonal ho, invert, map_smul]
  rw [hcomm, invert_invert]

structure PreservesMarking (F : E3 → E3) : Prop where
  origin : ∃ κ : (Fin 3 → ℝ) → ℝ, κ 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) κ 0 0 ∧
    ∀ᶠ x in ADM.infinity, (‖F x‖ ^ 2)⁻¹ =
      Real.exp (κ (kelvin (WithLp.ofLp x))) * (‖x‖ ^ 2)⁻¹
  frame : HasFDerivAt (compactMap F) (ContinuousLinearMap.id ℝ E3) 0

theorem marked_projection {A B : Representative} {Φ Ψ : Transform}
    (h : ProductIsometry A B Φ Ψ) (hm : PreservesMarking (project Φ)) :
    project Φ =ᶠ[ADM.infinity] id := by
  obtain ⟨ha, hra, hqa⟩ := A.orbit.radial_end
  obtain ⟨hb, hrb, hqb⟩ := B.orbit.radial_end
  obtain ⟨κ, h₀, hκ, hk⟩ := hm.origin
  obtain ⟨O, ho, he⟩ := h.projection.marked_rigid ha hb hqa hqb hra hrb
    (ADM.marked_radius h₀ hκ hk)
  have hO := (O.hasFDerivAt.congr_of_eventuallyEq (compact_linear ho he)).unique hm.frame
  rw [hO] at he
  exact he


def sectionTime (Φ : Transform) (x : E3) := Φ (includeSpace x) 0

theorem section_smooth {Φ : Transform} (h : ∀ᶠ p in atEnd, ContDiffAt ℝ ∞ Φ p) :
    ∀ᶠ x in ADM.infinity, ContDiffAt ℝ ∞ (sectionTime Φ) x := by
  filter_upwards [tendsto_include.eventually h] with x hx
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt.comp x
    (hx.comp x includeSpace.contDiff.contDiffAt)

theorem section_agreement {Φ : Transform} (hd : ∀ᶠ p in atEnd,
    DifferentiableAt ℝ Φ p ∧ fderiv ℝ Φ p vector = vector)
    (he : project Φ =ᶠ[ADM.infinity] id) :
    Φ =ᶠ[atEnd] change (sectionTime Φ) := by
  obtain ⟨R, hr, ht⟩ := eventually_tail.mp hd
  filter_upwards [(eventually_tail (P := fun p => p ∈ tail R)).mpr ⟨R, hr, fun _ h => h⟩,
      (tendsto_comap : Tendsto space atEnd ADM.infinity).eventually he] with p hp hx
  have hs : includeSpace (space p) ∈ tail R := by
    change R < eucR (spat (includeSpace (space p)))
    rw [← space_norm, space_include, space_norm]
    exact hp
  have hv := time_lines ht hs (p 0)
  rw [split_event] at hv
  have hu := split_event (Φ (includeSpace (space p)))
  change space (Φ (includeSpace (space p))) = space p at hx
  rw [hx] at hu
  rw [hv, ← hu, change, sectionTime, add_right_comm, split_event]

theorem pull_congr {Φ Ψ : Transform} {p : Event} (he : Φ =ᶠ[𝓝 p] Ψ)
    (hd : DifferentiableAt ℝ Φ p) (G : Spacetime) :
    pullMetric Φ G p = pullMetric Ψ G p := by
  have h : jacMat Φ p = jacMat Ψ p := by
    ext i j
    rw [jacMat_apply_eq hd, jacMat_apply_eq (hd.congr_of_eventuallyEq he.symm), he.fderiv_eq]
  rw [pullMetric, pullMetric, h, he.eq_of_nhds]

theorem ProductIsometry.equivalent {A B : Representative} {Φ Ψ : Transform}
    (h : ProductIsometry A B Φ Ψ) (hm : PreservesMarking (project Φ)) :
    A.Equivalent B := by
  have he := section_agreement (h.diff.and h.time) (marked_projection h hm)
  let f := sectionTime Φ
  have hc : ∀ᶠ p in atEnd, ContDiffAt ℝ ∞ f (space p) :=
    (tendsto_comap : Tendsto space atEnd ADM.infinity).eventually (section_smooth h.smooth)
  have hp : ∀ᶠ p in atEnd, pullMetric (change f) B.metric p = A.metric p := by
    filter_upwards [local_tail he, h.diff, h.metric] with p he hd hg
    exact (pull_congr he hd _).symm.trans hg
  obtain ⟨R, hr, hR⟩ := eventually_tail.mp (hc.and hp)
  have hf : ContDiffOn ℝ ∞ f (exterior R) := by
    intro x hx
    have hs : includeSpace x ∈ tail R := by
      change R < eucR (spat (includeSpace x))
      rw [← space_norm, space_include]
      exact hx
    have h' := (hR _ hs).1
    rw [space_include] at h'
    exact h'.contDiffWithinAt
  have hd (p : Event) (hp : p ∈ tail R) :=
    ((hR p hp).1.differentiableAt (by simp)).hasFDerivAt
  exact ⟨R, hr, f, hf, fun _ _ => spat_change _ _, fun _ _ => spat_change _ _,
    fun _ _ => inv_change _ _, fun _ _ => change_inv _ _, change_smooth hf, change_smooth hf.neg,
    fun p hp => determinant (hd p hp), fun p hp => fixes_time (hd p hp), fun p hp => (hR p hp).2⟩


theorem section_tendsto (f : E3 → ℝ) : Tendsto (change f) atEnd atEnd := by
  rw [show atEnd = comap space ADM.infinity from rfl, tendsto_comap_iff]
  simp only [Function.comp_def, space_change]
  exact tendsto_comap

theorem project_change (f : E3 → ℝ) : project (change f) = id := by
  funext x
  rw [project, space_change, space_include]
  rfl

theorem section_marked (f : E3 → ℝ) : PreservesMarking (project (change f)) := by
  rw [project_change]
  refine ⟨⟨fun _ => 0, rfl, hasFDerivAt_const _ _, Eventually.of_forall fun x => ?_⟩, ?_⟩
  · simp
  · have he : compactMap id = id := by
      funext x
      by_cases h : x = 0 <;> simp [h, compactMap, invert_invert]
    rw [he]
    exact hasFDerivAt_id _

/-- Marked spacetime isometry, without prescribing the form of either map. -/
def Representative.Isometric (A B : Representative) : Prop :=
  ∃ Φ Ψ : Transform, ProductIsometry A B Φ Ψ ∧ PreservesMarking (project Φ)

theorem Representative.isometric_of_equivalent {A B : Representative}
    (h : A.Equivalent B) : A.Isometric B := by
  obtain ⟨R, hr, f, -, he⟩ := h
  refine ⟨change f, change (-f), ⟨section_tendsto _, section_tendsto _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    section_marked f⟩
  · exact Eventually.of_forall (inv_change f)
  · exact Eventually.of_forall (change_inv f)
  · exact eventually_tail.mpr ⟨R, hr, fun _ hp => he.smooth.contDiffAt
      ((tail_open R).mem_nhds hp)⟩
  · exact eventually_tail.mpr ⟨R, hr, fun _ hp => he.inverse_smooth.contDiffAt
      ((tail_open R).mem_nhds hp)⟩
  · exact eventually_tail.mpr ⟨R, hr, he.time⟩
  · exact eventually_tail.mpr ⟨R, hr, he.metric⟩

theorem Representative.isometric_iff {A B : Representative} :
    A.Isometric B ↔ A.moments = B.moments := by
  rw [← equivalent_iff]
  exact ⟨fun ⟨_, _, h, hm⟩ => h.equivalent hm, isometric_of_equivalent⟩

/-- The quotient by changes of section is precisely the quotient by all marked
spacetime isometries between radial representatives. -/
theorem germ_eq_iff (A B : Representative) :
    Quotient.mk Representative.sameGerm A = Quotient.mk Representative.sameGerm B ↔
      A.Isometric B := by
  rw [Quotient.eq, Representative.isometric_iff]
  exact Representative.equivalent_iff

/-- Classification of marked stationary spacetime germs admitting radial representatives. -/
theorem spacetime_classification :
    (∀ A B : Representative, Quotient.mk Representative.sameGerm A =
      Quotient.mk Representative.sameGerm B ↔ A.Isometric B) ∧
    (∀ A : Representative, ∃ S > 0, ∀ p ∈ tail S, VacuumAt A.metric p ∧
      (A.orbit.γ (spat p)).PosDef) ∧
    Function.Bijective (fun A : Germ => (⟨moments A, admissible A⟩ : {m // Admissible m})) :=
  ⟨germ_eq_iff, vacuum_classification⟩

end

end StationaryEnds.Marked
