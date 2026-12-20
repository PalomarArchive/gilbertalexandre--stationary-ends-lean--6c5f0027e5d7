module

public import StationaryEnds.Completion.VacuumTwist
public import StationaryEnds.Completion.OrbitNormalization
public import StationaryEnds.Completion.HansenEstimates
public import StationaryEnds.Completion.CoframeChart
public import StationaryEnds.Completion.ExteriorSpacetime

/-!
# Theorem 2 from normalized stationary vacuum

With all-orders metric decay the twist has a finite limit. Fix its
additive constant there, apply the critical barrier, and upgrade the
Hansen pair by the interior elliptic estimates. This yields the analytic
compactification without falloff hypotheses on the norm or shift
beyond the time normalization.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {x : R3}

theorem VacuumAt.shift_constant (h : VacuumAt Q v w α x) (d : ℝ) :
    VacuumAt Q v (fun y => w y - d) α x := by
  refine ⟨h.positive,h.lapse,h.metric,h.norm,h.potential.sub contDiffAt_const,
    h.shift,?_,h.ricci⟩
  intro i j
  have he (k : Fin 3) : pd k (inCoords (fun y => w y - d)) (vec x) =
      pd k (inCoords w) (vec x) := by
    change pd k (fun y => inCoords w y - d) (vec x) = _
    rw [pd,pd,fderiv_sub_const]
  rw [h.twist]
  simp only [twistComp,he]

theorem RawVacuumAt.flatChart (h : ∀ᶠ y in infinity, RawVacuumAt Q v α y)
    (hq : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y)
    (hd : ∀ n i j, Completion.Estimate cartesian n (-(3/2))
      (fun y => Q y i j - (1:Mat3) i j)) : FlatChart Q :=
  ⟨h.mono fun _ hy => by simpa using hy.positive.isHermitian.eq,hq,
    fun i j => vanishing_of_estimate (by norm_num : -(3/2:ℝ) < 0) (fun n => hd n i j)⟩

theorem RawVacuumAt.normalized_twist (h : ∀ᶠ y in infinity, RawVacuumAt Q v α y)
    (hq : FlatChart Q) (hv : Tendsto v infinity (𝓝 1)) :
    ∃ w : Scalar, Tendsto w infinity (𝓝 0) ∧
      ∀ᶠ y in infinity, VacuumAt Q v w α y ∧ StationaryAt Q v w y := by
  obtain ⟨p,hp⟩ := stationary h hq.smooth
  obtain ⟨s,d,hs,ht,hw,_⟩ := Orbit.limits (β:=3/4) hq (hp.mono fun _ hy => hy.2)
    (by norm_num) (by norm_num)
  let _ : infinity.NeBot := by rw [infinity_eq_cocompact]; infer_instance
  have he := tendsto_nhds_unique ht hv
  subst s
  refine ⟨fun y => p y - d,by simpa using hw.sub_const d,?_⟩
  filter_upwards [hp] with y hy
  refine ⟨hy.1.shift_constant d,?_⟩
  simpa using hy.2.normalize hs d

theorem FlatChart.hansen_decay (h : FlatChart Q) (hg : weight.Improved Q)
    (ho : ∀ᶠ y in infinity, StationaryAt Q v w y)
    (hv : Tendsto v infinity (𝓝 1)) (hw : Tendsto w infinity (𝓝 0))
    (n : ℕ) (k : Fin 2) :
    Completion.Estimate cartesian n (-1) (hansenPair v w k) := by
  have ht (k : Fin 2) : Tendsto (hansenPair v w k) infinity (𝓝 0) := by
    have hm := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hv.pow 2)).sub (hw.pow 2)
    fin_cases k
    · simpa only [one_pow,zero_pow (by decide : 2 ≠ 0),sub_self,sub_zero,zero_div] using!
        hm.div (hv.const_mul 4) (by norm_num)
    · simpa only [zero_div] using! hw.div (hv.const_mul 2) (by norm_num)
  exact h.estimate_hansen (β:=1)
    (fun i => weight.critical_decay h hg (ho.mono fun _ hy => hy.absorbing i) (ht i))
    (ho.mono fun _ hy => hy.smooth_hansen) (ho.mono fun _ hy => hy.physical_orbit) n k

/-- With a normalized Killing field only metric decay is needed in
the all-orders version. Neither the twist nor asymptotic estimates on
the shift or the norm are supplied. -/
theorem RawVacuumAt.exterior (h : ∀ᶠ y in infinity, RawVacuumAt Q v α y)
    (hq : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y)
    (hd : ∀ n i j, Completion.Estimate cartesian n (-(3/2))
      (fun y => Q y i j - (1:Mat3) i j))
    (hv : Tendsto v infinity (𝓝 1)) :
    ∃ w : Scalar, Tendsto w infinity (𝓝 0) ∧ ∀ n, VacuumExterior n Q v w α := by
  have hf := flatChart h hq hd
  obtain ⟨w,hw,he⟩ := normalized_twist h hf hv
  exact ⟨w,hw,fun n => ⟨he.mono fun _ hy => hy.1,hd n,
    hf.hansen_decay (hd 1) (he.mono fun _ hy => hy.2) hv hw n⟩⟩

theorem theorem2_raw (h : ∀ᶠ y in infinity, RawVacuumAt Q v α y)
    (hq : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y)
    (hd : ∀ n i j, Completion.Estimate cartesian n (-(3/2))
      (fun y => Q y i j - (1:Mat3) i j))
    (hv : Tendsto v infinity (𝓝 1)) :
    ∃ (w : Scalar) (d : R3 → R3), Tendsto w infinity (𝓝 0) ∧
      (∀ n, VacuumExterior n Q v w α) ∧
      Straightens 6 (exteriorConnection (physicalForm Q)) d ∧
      Compactifies Q v w α (displaced d) := by
  obtain ⟨w,hw,he⟩ := RawVacuumAt.exterior h hq hd hv
  obtain ⟨d,hd',hc⟩ := theorem2_cartesian_spacetime (he 7) hq (h.mono fun _ hy => hy.shift)
  exact ⟨w,d,hw,he,hd',hc⟩

end StationaryEnds.Completion.Coupled.Ernst
