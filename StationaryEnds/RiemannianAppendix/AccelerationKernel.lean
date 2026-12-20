module

public import StationaryEnds.RiemannianAppendix.BoundaryLogarithm
public import StationaryEnds.RiemannianAppendix.LiftGeodesics

/-!
# A small global acceleration from a controlled metric jet

On a fixed phase-space ball this is the geodesic acceleration of the
lifted metric. The cutoff makes it a globally smooth perturbation. The
size of two metric derivatives controls the Lipschitz constant, while
each further derivative only affects the corresponding higher bound.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Lift

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff

abbrev Phase := E3 × E3
/-- Use the induced normed-space instances when nesting operator spaces. -/
abbrev Operator (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

abbrev Grad := Operator E3 Bil3
abbrev Data := Bil3 × Grad × Phase

def bump : ContDiffBump (0 : Phase) := ⟨9,10,by norm_num,by norm_num⟩

def force (H : E3 → Bil3) (p : Phase) : E3 :=
  bump p • (-(MetricConnection.christoffel H p.1 p.2 p.2))

theorem force_true {H : E3 → Bil3} {p : Phase} (hp : ‖p‖ ≤ 9) :
    force H p = -(MetricConnection.christoffel H p.1 p.2 p.2) := by
  have h : p ∈ closedBall 0 bump.rIn := by simpa [mem_closedBall,bump] using hp
  rw [force,bump.one_of_mem_closedBall h,one_smul]

theorem force_outside {H : E3 → Bil3} {p : Phase} (hp : 10 < ‖p‖) :
    force H =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  have h : bump.rOut ≤ dist q 0 := by simpa [bump] using hq.le
  rw [force,bump.zero_of_le_dist h,zero_smul]

def contracted (Q : Grad) (v : E3) : E3 →L[ℝ] ℝ :=
  (Q.flip v).flip v

def forceData (p : Data) :=
  let G := p.1
  let Q := p.2.1
  let v := p.2.2.2
  bump p.2.2 • (-((1/2 : ℝ) • (G.inverse (Q v v) + G.inverse (Q v v) -
    G.inverse (contracted Q v))))

theorem forceData_smooth {p : Data} (hp : ‖p.1 - flatMetric‖ ≤ 1/2) :
    ContDiffAt ℝ ∞ forceData p := by
  have hpos (v : E3) (hv : v ≠ 0) : 0 < p.1 v v := by
    have ht := (abs_le.mp (quad_estimate hp v)).1
    nlinarith [norm_pos_iff.mpr hv]
  have hG : ContDiffAt ℝ ∞ (fun y : Data => y.1.inverse) p :=
    (nondegenerate hpos).contDiffAt_map_inverse.comp _ contDiffAt_fst
  have hQ : ContDiff ℝ ∞ (fun y : Data => y.2.1) := contDiff_snd.fst
  have hv : ContDiff ℝ ∞ (fun y : Data => y.2.2.2) := contDiff_snd.snd.snd
  have ha : ContDiff ℝ ∞ (fun y : Data => y.2.1 y.2.2.2 y.2.2.2) :=
    (hQ.clm_apply hv).clm_apply hv
  have hb : ContDiff ℝ ∞ (fun y : Data => contracted y.2.1 y.2.2.2) := by
    rw [contDiff_clm_apply_iff]
    intro w
    exact ((hQ.clm_apply contDiff_const).clm_apply hv).clm_apply hv
  have hc : ContDiff ℝ ∞ (fun y : Data => bump y.2.2) :=
    bump.contDiff.comp contDiff_snd.snd
  exact hc.contDiffAt.smul (((((hG.clm_apply ha.contDiffAt).add
    (hG.clm_apply ha.contDiffAt)).sub (hG.clm_apply hb.contDiffAt)).const_smul
    (1/2 : ℝ)).neg)

def inputs := closedBall flatMetric (1/2) ×ˢ
  (closedBall (0:Grad) 1 ×ˢ closedBall (0:Phase) 10)

theorem inputs_compact : IsCompact inputs := by
  have : ProperSpace Bil3 := FiniteDimensional.proper_real Bil3
  have : ProperSpace Grad := FiniteDimensional.proper_real Grad
  exact (isCompact_closedBall flatMetric (1/2)).prod
    ((isCompact_closedBall (0:Grad) 1).prod (isCompact_closedBall _ _))

theorem data_bound (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ inputs, JetAt k B forceData z := by
  refine JetAt.compact inputs_compact (fun p hp => forceData_smooth ?_) k
  have he : dist p.1 flatMetric = ‖p.1 - flatMetric‖ := dist_eq_norm p.1 flatMetric
  exact he.symm.le.trans (mem_closedBall.mp hp.1)

def data (H : E3 → Bil3) (ε : ℝ) (p : Phase) : Data :=
  (H p.1, ε⁻¹ • fderiv ℝ H p.1, p)

theorem force_factor {ε : ℝ} (he : 0 < ε) (H : E3 → Bil3) :
    force H = ε • (forceData ∘ data H ε) := by
  funext p
  rw [Pi.smul_apply,Function.comp_apply,force,christoffel_apply]
  have hc (Q : Grad) (v : E3) :
      contracted (ε⁻¹ • Q) v = ε⁻¹ • contracted Q v := by
    ext w : 1
    rfl
  simp only [data,forceData,hc,smul_apply,map_smul,← smul_add,← smul_sub,
    smul_comm (1/2 : ℝ) ε⁻¹, ← smul_neg, smul_comm (bump p) ε⁻¹,smul_inv_smul₀ he.ne']
  rfl


end StationaryEnds.RiemannianAppendix.Lift
