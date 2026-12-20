module

public import StationaryEnds.PowerInvariants

/-!
# Recovering stationary fields on a full tail

The coordinate equation ∂₀g = 0 makes the metric constant on entire
stationary lines. Its time row and its spatial block then determine the
lapse, shift and orbit metric without any separate asymptotic assumptions
on these fields.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Matrix SectionChange

variable {β : ℝ} {g h : Spacetime}

theorem PowerMetric.congr (hg : PowerMetric β g) (he : g =ᶠ[atEnd] h) :
    PowerMetric β h := by
  have he' := local_tail he
  have hp (p : Event) (hx : g =ᶠ[𝓝 p] h) (i j k : Fin 4) :
      pd i (fun z => g z j k) p = pd i (fun z => h z j k) p :=
    pd_congr (hx.mono fun _ hq => congrArg (fun M => M j k) hq) i
  refine ⟨hg.positive, ?_, ?_, ?_⟩
  · filter_upwards [he', hg.smooth] with p hx hs
    have hx' : g =ᶠ[𝓝 p] h := hx
    refine ⟨hx'.eq_of_nhds ▸ hs.1, fun i j => ?_⟩
    exact (hs.2 i j).congr_of_eventuallyEq
      (hx'.symm.mono fun _ hq => congrArg (fun M => M i j) hq)
  · filter_upwards [he', hg.stationary] with p hx hs
    intro i j
    exact (hp p hx 0 i j).symm.trans (hs i j)
  · obtain ⟨C, hC, hc⟩ := hg.bounds
    refine ⟨C, hC, ?_⟩
    filter_upwards [he', hc] with p hx hb
    have hx' : g =ᶠ[𝓝 p] h := hx
    refine ⟨fun i j => ?_, fun i j k => ?_, fun i j k l => ?_⟩
    · rw [← hx'.eq_of_nhds]
      exact hb.1 i j
    · rw [← hp p hx i j k]
      exact hb.2.1 i j k
    · have hd : pd j (fun z => g z k l) =ᶠ[𝓝 p] pd j (fun z => h z k l) :=
        hx'.eventuallyEq_nhds.mono fun _ hq => hp _ hq j k l
      rw [← pd_congr hd]
      exact hb.2.2 i j k l

theorem PowerFalloff.congr (hg : PowerFalloff β g) (he : g =ᶠ[atEnd] h) :
    PowerFalloff β h := (hg.powerMetric.congr he).power

/-- Constancy on the complete time lines, obtained directly from the
vanishing time derivative of every component. -/
theorem PowerFalloff.stationary_lines (hg : PowerFalloff β g) :
    ∀ᶠ p in atEnd, g p = g (zeroSection (spat p)) := by
  obtain ⟨R, hR, hs⟩ := eventually_tail.mp (hg.smooth.and hg.stationary)
  refine eventually_tail.mpr ⟨R, hR, fun p hp => ?_⟩
  let q := includeSpace (space p)
  ext i j
  let f := fun s : ℝ => g (q + s • vector) i j
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have ht : q + s • vector ∈ tail R := by
      change R < eucR (spat (includeSpace (space p) + s • vector))
      rw [← space_norm, map_add, map_smul, space_zero, smul_zero, add_zero, space_include,
        space_norm]
      exact hp
    have hv : HasDerivAt (fun r : ℝ => r • vector) vector s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const vector
    have hh := ((hs _ ht).1.metricNear.diff i j).hasFDerivAt.comp_hasDerivAt s (hv.const_add q)
    rw [show fderiv ℝ (fun z => g z i j) (q + s • vector) vector = 0 from (hs _ ht).2 i j] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) (p 0) 0
  simp only [f, q, split_event, zero_smul, add_zero] at he
  rw [zeroSection_apply]
  exact he

noncomputable def cartesianLapse (g : Spacetime) (x : Space) : ℝ :=
  -g (zeroSection x) 0 0

noncomputable def cartesianShift (g : Spacetime) (x : Space) (i : Fin 3) : ℝ :=
  -g (zeroSection x) i.succ 0 / cartesianLapse g x

noncomputable def cartesianOrbit (g : Spacetime) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => cartesianLapse g x * g (zeroSection x) i.succ j.succ +
    g (zeroSection x) i.succ 0 * g (zeroSection x) j.succ 0

theorem PowerFalloff.cartesianLapse_limit (hg : PowerFalloff β g) :
    Tendsto (cartesianLapse g) infinity (𝓝 1) := by
  simpa only [eta4, blk4_zero_zero, neg_neg] using!
    (hg.slice_entry 0 0).value.neg

theorem spat_atEnd : Tendsto spat atEnd infinity := by
  rw [Punctured.outer_eq]
  exact tendsto_comap

theorem PowerFalloff.recover (hg : PowerFalloff β g) :
    g =ᶠ[atEnd] stat4 (cartesianLapse g) (cartesianShift g) (cartesianOrbit g) := by
  have ht := hg.cartesianLapse_limit.eventually (lt_mem_nhds one_pos)
  filter_upwards [hg.stationary_lines, spat_atEnd.eventually ht,
    spat_atEnd.eventually (tendsto_zeroSection.eventually hg.smooth)] with p hp hv hs
  rw [hp]
  ext i j
  simp only [stat4]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · rw [stationaryMetric4D_zero_zero, cartesianLapse, neg_neg]
  · rw [stationaryMetric4D_zero_succ, cartesianShift,
      symm_apply_of_transpose hs.symm.self_of_nhds 0 b.succ]
    field_simp
  · rw [stationaryMetric4D_succ_zero, cartesianShift]
    field_simp
  · rw [stationaryMetric4D_succ_succ, cartesianShift, cartesianShift, cartesianOrbit,
      Matrix.of_apply]
    field_simp
    ring

/-- Every stationary Cartesian metric satisfying the two-jet falloff
condition has the stationary product form on a full spatial tail. -/
theorem PowerFalloff.exists_stat4 (hg : PowerFalloff β g) :
    ∃ (V : Space → ℝ) (α : Space → Space) (γ : ADM.Coefficients),
      g =ᶠ[atEnd] stat4 V α γ ∧ PowerFalloff β (stat4 V α γ) :=
  ⟨_, _, _, hg.recover, hg.congr hg.recover⟩

end StationaryEnds.Marked
