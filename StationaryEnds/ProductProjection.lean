module

public import StationaryEnds.MarkedVacuum
public import StationaryEnds.VacuumEnd.RadialRigidity

/-!
# Projection of a stationary spacetime isometry to the orbit metric

Isometries here are maps of four-dimensional full tails. No product ansatz
is imposed on the maps and neither shift need decay. Commutation with the
time vector, integrated on its complete lines, yields a well-defined orbit
map. Taking a two-by-two Gram determinant then recovers the orbit metric.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Set Matrix SectionChange
open scoped ContDiff

noncomputable section

abbrev Transform := Event → Event

/-- Joint neighbourhoods of spatial infinity, uniform over the full time axis. -/
def atEnd : Filter Event := comap space ADM.infinity

theorem eventually_tail {P : Event → Prop} :
    (∀ᶠ p in atEnd, P p) ↔ ∃ R > 0, ∀ p ∈ tail R, P p := by
  rw [atEnd, eventually_comap, ADM.eventually_iff]
  constructor
  · rintro ⟨R, hr, h⟩
    refine ⟨R, hr, fun p hp => h (space p) ?_ p rfl⟩
    rw [space_norm]
    exact hp
  · rintro ⟨R, hr, h⟩
    refine ⟨R, hr, ?_⟩
    rintro _ hx p rfl
    rw [space_norm] at hx
    exact h p hx

def includeSpace : E3 →L[ℝ] Event := LinearMap.toContinuousLinearMap
  { toFun := fun x => slice (WithLp.ofLp x)
    map_add' := by
      intro x y
      ext i
      cases i using Fin.cases <;> simp [slice]
    map_smul' := by
      intro a x
      ext i
      cases i using Fin.cases <;> simp [slice] }

theorem space_include (x : E3) : space (includeSpace x) = x := by
  change space (slice (WithLp.ofLp x)) = x
  rw [space_eq, spat_slice, WithLp.toLp_ofLp]

theorem include_zero (x : E3) : includeSpace x 0 = 0 := by
  change slice (WithLp.ofLp x) 0 = 0
  simp [slice]

theorem split_event (p : Event) : includeSpace (space p) + p 0 • vector = p := by
  change slice (spat p) + p 0 • vector = p
  ext i
  cases i using Fin.cases <;> simp [slice, spat, vector]

theorem tendsto_include : Tendsto includeSpace ADM.infinity atEnd := by
  rw [atEnd, tendsto_comap_iff]
  simp only [Function.comp_def, space_include]
  exact tendsto_id

def project (Φ : Transform) (x : E3) := space (Φ (includeSpace x))

theorem project_tendsto {Φ : Transform} (h : Tendsto Φ atEnd atEnd) :
    Tendsto (project Φ) ADM.infinity ADM.infinity :=
  tendsto_comap.comp (h.comp tendsto_include)

theorem project_fderiv {Φ : Transform} {x : E3}
    (h : DifferentiableAt ℝ Φ (includeSpace x)) (v : E3) :
    fderiv ℝ (project Φ) x v = space (fderiv ℝ Φ (includeSpace x) (includeSpace v)) := by
  have hp := space.hasFDerivAt.comp x (h.hasFDerivAt.comp x includeSpace.hasFDerivAt)
  change fderiv ℝ (space ∘ Φ ∘ includeSpace) x v = _
  rw [hp.fderiv]
  rfl

theorem time_lines {Φ : Transform} {R : ℝ}
    (h : ∀ p ∈ tail R, DifferentiableAt ℝ Φ p ∧ fderiv ℝ Φ p vector = vector)
    {p : Event} (hp : p ∈ tail R) (t : ℝ) : Φ (p + t • vector) = Φ p + t • vector := by
  let f := fun s : ℝ => Φ (p + s • vector) - s • vector
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hs : p + s • vector ∈ tail R := by
      change R < eucR (spat (p + s • vector))
      rw [← space_norm, map_add, map_smul, space_zero, smul_zero, add_zero, space_norm]
      exact hp
    have hv : HasDerivAt (fun r : ℝ => r • vector) vector s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const vector
    have hf := ((h _ hs).1.hasFDerivAt.comp_hasDerivAt s (hv.const_add p)).sub hv
    rw [(h _ hs).2, sub_self] at hf
    exact hf
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [f, zero_smul, add_zero, sub_zero, sub_eq_iff_eq_add] using he

theorem project_eq {Φ : Transform} (h : ∀ᶠ p in atEnd,
    DifferentiableAt ℝ Φ p ∧ fderiv ℝ Φ p vector = vector) :
    ∀ᶠ p in atEnd, space (Φ p) = project Φ (space p) := by
  obtain ⟨R, hr, he⟩ := eventually_tail.mp h
  refine eventually_tail.mpr ⟨R, hr, fun p hp => ?_⟩
  have ht : includeSpace (space p) ∈ tail R := by
    change R < eucR (spat (includeSpace (space p)))
    rw [← space_norm, space_include, space_norm]
    exact hp
  have hm := time_lines he ht (p 0)
  rw [split_event] at hm
  rw [hm, map_add, map_smul, space_zero, smul_zero, add_zero]
  rfl


theorem jacobian_action {Φ : Transform} {p : Event} (hd : DifferentiableAt ℝ Φ p)
    (v : Event) : jacMat Φ p *ᵥ v = fderiv ℝ Φ p v := by
  have hv : ∑ i, v i • (Pi.single i 1 : Event) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hv]
  ext i
  simp [Matrix.mulVec, dotProduct, jacMat_apply_eq hd, Finset.sum_apply, mul_comm]

theorem pairing_pull {Φ : Transform} {p : Event} (hd : DifferentiableAt ℝ Φ p)
    {g g' : Spacetime} (he : pullMetric Φ g' p = g p) (v w : Event) :
    v ⬝ᵥ (g p *ᵥ w) =
      fderiv ℝ Φ p v ⬝ᵥ (g' (Φ p) *ᵥ fderiv ℝ Φ p w) := by
  rw [← he, pullMetric, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, jacobian_action hd, jacobian_action hd]

theorem stationary_pairing (V : ℝ) (α : Space) (γ : Matrix (Fin 3) (Fin 3) ℝ)
    (v w : Event) :
    v ⬝ᵥ (stationaryMetric4D V α γ *ᵥ w) =
      -V * (v 0 + α ⬝ᵥ spat v) * (w 0 + α ⬝ᵥ spat w) +
      V⁻¹ * matBil γ (space v) (space w) := by
  simp [stationaryMetric4D, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three,
    space_eq, spat, matBil_apply]
  ring

theorem orbit_pairing (A : Representative) (p v w : Event) :
    ADM.form A.orbit.γ (space p) (space v) (space w) =
      (vector ⬝ᵥ (A.metric p *ᵥ v)) * (vector ⬝ᵥ (A.metric p *ᵥ w)) -
        (vector ⬝ᵥ (A.metric p *ᵥ vector)) * (v ⬝ᵥ (A.metric p *ᵥ w)) := by
  have hz : spat vector = 0 := spatL_single_zero
  have ho : vector 0 = 1 := by simp [vector]
  have hv := (A.orbit.V_pos (spat p)).ne'
  simp only [Representative.metric, Orbit.metric, stat4, stationary_pairing, ho, hz,
    dotProduct_zero, space_zero, map_zero, _root_.zero_apply, add_zero,
    mul_zero, mul_one]
  change matBil (A.orbit.γ (spat p)) (space v) (space w) = _
  field_simp
  ring

theorem projection_pairing {A B : Representative} {Φ : Transform} {x : E3}
    (hd : DifferentiableAt ℝ Φ (includeSpace x))
    (ht : fderiv ℝ Φ (includeSpace x) vector = vector)
    (he : pullMetric Φ B.metric (includeSpace x) = A.metric (includeSpace x))
    (v w : E3) :
    ADM.form A.orbit.γ x v w =
      ADM.form B.orbit.γ (project Φ x) (fderiv ℝ (project Φ) x v)
        (fderiv ℝ (project Φ) x w) := by
  have h := orbit_pairing A (includeSpace x) (includeSpace v) (includeSpace w)
  simp only [space_include, pairing_pull hd he, ht, ← orbit_pairing B] at h
  rw [project_fderiv hd, project_fderiv hd]
  exact h


/-- A spacetime isometry of full tails carrying the normalized time field to itself. -/
structure ProductIsometry (A B : Representative) (Φ Ψ : Transform) : Prop where
  sends : Tendsto Φ atEnd atEnd
  returns : Tendsto Ψ atEnd atEnd
  left : Ψ ∘ Φ =ᶠ[atEnd] id
  right : Φ ∘ Ψ =ᶠ[atEnd] id
  smooth : ∀ᶠ p in atEnd, ContDiffAt ℝ ∞ Φ p
  inverse_smooth : ∀ᶠ p in atEnd, ContDiffAt ℝ ∞ Ψ p
  time : ∀ᶠ p in atEnd, fderiv ℝ Φ p vector = vector
  metric : ∀ᶠ p in atEnd, pullMetric Φ B.metric p = A.metric p

theorem local_tail {P : Event → Prop} (h : ∀ᶠ p in atEnd, P p) :
    ∀ᶠ p in atEnd, ∀ᶠ q in 𝓝 p, P q := by
  obtain ⟨R, hr, hp⟩ := eventually_tail.mp h
  exact eventually_tail.mpr ⟨R, hr, fun p h =>
    ((tail_open R).eventually_mem h).mono hp⟩

namespace ProductIsometry

variable {A B : Representative} {Φ Ψ : Transform} (h : ProductIsometry A B Φ Ψ)
include h

theorem diff : ∀ᶠ p in atEnd, DifferentiableAt ℝ Φ p :=
  h.smooth.mono fun _ hp => hp.differentiableAt (by simp)

theorem inv_diff : ∀ᶠ p in atEnd, DifferentiableAt ℝ Ψ p :=
  h.inverse_smooth.mono fun _ hp => hp.differentiableAt (by simp)

theorem inverse_time : ∀ᶠ p in atEnd, fderiv ℝ Ψ p vector = vector := by
  filter_upwards [h.returns.eventually (local_tail h.left), h.right,
    h.returns.eventually h.diff, h.inv_diff, h.returns.eventually h.time] with p hl hr hd hi ht
  change Φ (Ψ p) = p at hr
  have h' : Ψ ∘ Φ =ᶠ[𝓝 (Ψ p)] id := hl
  have he := congrArg (fun f : Event →L[ℝ] Event => f vector) (h'.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp _ (by rwa [hr]) hd, fderiv_id, ContinuousLinearMap.comp_apply, ht, hr] at he
  exact he

theorem projection : ADM.ExteriorIsometry A.orbit.γ B.orbit.γ (project Φ) (project Ψ) := by
  refine ⟨project_tendsto h.sends, project_tendsto h.returns, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [tendsto_include.eventually h.left,
      (h.sends.comp tendsto_include).eventually (project_eq (h.inv_diff.and h.inverse_time))]
      with x hl he
    change project Ψ (space (Φ (includeSpace x))) = x
    change Ψ (Φ (includeSpace x)) = includeSpace x at hl
    simp only [Function.comp_apply] at he
    rw [← he, hl, space_include]
  · filter_upwards [tendsto_include.eventually h.right,
      (h.returns.comp tendsto_include).eventually (project_eq (h.diff.and h.time))]
      with x hr he
    change project Φ (space (Ψ (includeSpace x))) = x
    change Φ (Ψ (includeSpace x)) = includeSpace x at hr
    simp only [Function.comp_apply] at he
    rw [← he, hr, space_include]
  · filter_upwards [tendsto_include.eventually h.smooth] with x hx
    exact space.contDiff.contDiffAt.comp x
      ((hx.of_le (by simp)).comp x includeSpace.contDiff.contDiffAt)
  · filter_upwards [tendsto_include.eventually h.inv_diff] with y hy
    exact space.differentiableAt.comp y (hy.comp y includeSpace.differentiableAt)
  · filter_upwards [tendsto_include.eventually h.diff, tendsto_include.eventually h.time,
      tendsto_include.eventually h.metric] with x hd ht hm
    exact projection_pairing hd ht hm

end ProductIsometry

end

end StationaryEnds.Marked
