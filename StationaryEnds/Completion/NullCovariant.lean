module

public import StationaryEnds.Completion.RadialSymbols
public import StationaryEnds.Completion.NullParameter

/-!
# Actual covariant jets in the rescaled metric

The projected derivatives are computed from the metric connection. The
diagonal-symbol identities turn differentiation into the formal rank
recursion. The radial Ricci constraint determines the initial curvature
coefficient at every order.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open Hansen Full4D SeriesL1

variable {g : Point → Eikonal.Mat} {κ φ σ : Point → ℝ} {R : ℝ} {x : Point}
  {n : ℕ} {T : ℝ → TField n} {F : Series}

theorem ray_spray (C : RadialRicciData R g (inverse g) σ)
    (hx : x ∈ Metric.ball (0:Point) R) : chrV g (inverse g) x x = 0 := by
  ext k
  rw [chrV,Pi.zero_apply,← C.ray_christoffel hx k]

theorem ray_square (C : RadialRicciData R g (inverse g) σ)
    (hx : x ∈ Metric.ball (0:Point) R) : gqM (g x) x = sqR x := by
  rw [gqM,← C.metric_radial hx]

theorem jet_one : jet (fun _ => (1:ℝ)) = 1 := by simpa using jet_nat 1

theorem jet_two : jet (fun _ => (2:ℝ)) = 2 := by simpa using jet_nat 2

theorem jet_step {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) (hk : AnalyticAt ℝ κ 0)
    (he : jet (eulerF κ) = logRate F) (k : ℕ) :
    jet (fun x => eulerF f x - (k * (1+2*eulerF κ x)) * f x) = raise F k (jet f) := by
  have ha := analyticAt_eulerF hk
  have hu : AnalyticAt ℝ (fun x => 1 + 2*eulerF κ x) 0 :=
    analyticAt_const.add (analyticAt_const.mul ha)
  rw [jet_sub (analyticAt_eulerF hf) ((analyticAt_const.fun_mul hu).fun_mul hf),
    jet_euler hf,jet_product (analyticAt_const.fun_mul hu) hf,jet_product analyticAt_const hu,
    jet_add analyticAt_const (analyticAt_const.fun_mul ha),jet_product analyticAt_const ha,
    jet_nat,jet_one,jet_two,he]
  rfl

theorem symbol_trace (C : RadialRicciData R g (inverse g) σ)
    (h : Good g κ φ (phasePoint 0).1) (hT : RegularT T (phasePoint 0).1) :
    Kerr.TraceEq (cfun (covDeriv (G g κ 1) (I g κ 1) (T 1)))
      (fun x => eulerF (cfun (T 1)) x -
        (n * (1+2*eulerF κ x)) * cfun (T 1) x) := by
  have ha := analyticAt_cfun (Q:=T 1) (fun i => (hT i).slice)
  have hb : AnalyticAt ℝ (fun x => n * (1+2*eulerF κ x)) 0 :=
    analyticAt_const.mul (analyticAt_const.add
      (analyticAt_const.mul (analyticAt_eulerF h.k)))
  refine Kerr.TraceEq.of_remainder ((analyticAt_eulerF ha).fun_sub (hb.fun_mul ha))
    (error_analytic h hT.symbol_an) ?_
  filter_upwards [regular_diagonal h,tensor_diagonal hT,RadialRicciData.ball_mem_nhds C.zero_mem]
    with y hy ht hm
  have he := radial_symbol_step hy (ray_spray C hm) (ray_square C hm) ht
  rw [D_symbol (z:=phasePoint y) ht] at he
  exact he

theorem jet_leading {Q : TField n} (hQ : ∀ i, AnalyticAt ℝ (Q i) 0) :
    coeff n (jet (cfun Q)) = rank n (atZero Q) := by
  rw [coeff_jet,taylorTensor_cfun hQ,map_smul,rank_sym,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr n.factorial_ne_zero

/-- The series of trace-free symmetrized covariant derivatives of a
rank-`n` field in an orthonormal basis at the base point. -/
def covSeries (g gi : Point → Eikonal.Mat) (Q : TField n) : Series :=
  PowerSeries.mk fun j => (j.factorial : ℝ)⁻¹ •
    rank (n+j) (atZero (covDerivIter g gi Q j))

def derived (g : Point → Eikonal.Mat) (κ : Point → ℝ) (T : ℝ → TField n)
    (j : ℕ) (t : ℝ) : TField (n+j) :=
  covDerivIter (G g κ t) (I g κ t) (T t) j

theorem derived_regular (h : Good g κ φ (phasePoint 0).1)
    (hT : RegularT T (phasePoint 0).1) (j : ℕ) :
    RegularT (derived g κ T j) (phasePoint 0).1 := by
  induction j with
  | zero => exact hT
  | succ j ih => exact h.data.cov ih

theorem jet_covariant (C : RadialRicciData R g (inverse g) σ)
    (h : Good g κ φ (phasePoint 0).1) (hT : RegularT T (phasePoint 0).1)
    (he : jet (eulerF κ) = logRate F) (j : ℕ) :
    jet (cfun (derived g κ T (j+1) 1)) =
      raise F (n+j) (jet (cfun (derived g κ T j 1))) := by
  have hr := derived_regular h hT j
  exact (jet_trace (symbol_trace C h hr)).trans
    (jet_step (analyticAt_cfun (fun i => (hr i).slice)) h.k he _)

theorem covSeries_eq {B : Series} (C : RadialRicciData R g (inverse g) σ)
    (h : Good g κ φ (phasePoint 0).1) (hT : RegularT T (phasePoint 0).1)
    (he : jet (eulerF κ) = logRate F) (hF : coeff 0 F = 1)
    (hB : jet (cfun (T 1)) = weight F n B) :
    covSeries (G g κ 1) (I g κ 1) (T 1) = B := by
  refine PowerSeries.ext fun j => ?_
  have hc := recursive_coeff (P:=fun j => jet (cfun (derived g κ T j 1))) hF hB
    (jet_covariant C h hT he) j
  have ht (i) : AnalyticAt ℝ (derived g κ T j 1 i) 0 :=
    (derived_regular h hT j i).slice
  rw [jet_leading ht] at hc
  rw [covSeries,PowerSeries.coeff_mk]
  change (j.factorial : ℝ)⁻¹ • rank (n+j) (atZero (derived g κ T j 1)) = _
  rw [hc,psJet,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr j.factorial_ne_zero

def ricciTensor (g : Point → Eikonal.Mat) (κ : Point → ℝ) (t : ℝ) :=
  tfRicciField (G g κ t) (I g κ t)

theorem radial_ricci_tensor (g : Point → Eikonal.Mat) (κ : Point → ℝ) (x : Point) :
    cfun (ricciTensor g κ 1) x = atDiagonal (rho g κ) x := by
  show ∑ i : Fin (1 + 1) → Fin 3, tfRicci (G g κ 1) (I g κ 1) (i 0) (i 1) x *
      ∏ q, x (i q) = _
  rw [sum_fun_succ]
  simp only [sum_fun_succ,Fin.cons_zero,Fin.cons_one,prod_cons,Fin.prod_univ_zero,mul_one,
    Fintype.sum_unique,atDiagonal,rho,phasePoint,curvature]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem ricci_jet (C : RadialRicciData R g (inverse g) σ)
    (h : Good g κ φ (phasePoint 0).1) (he : jet (eulerF κ) = logRate F) :
    jet (cfun (ricciTensor g κ 1)) =
      logRate F - X * derivative (logRate F) + logRate F ^ 2 := by
  have ha : AnalyticAt ℝ (eulerF κ) 0 := analyticAt_eulerF h.k
  have hb := analyticAt_eulerF ha
  have ht : Kerr.TraceEq (cfun (ricciTensor g κ 1))
      (fun y => eulerF κ y - eulerF (eulerF κ) y + eulerF κ y * eulerF κ y) := by
    refine Kerr.TraceEq.of_remainder ((ha.fun_sub hb).fun_add (ha.fun_mul ha))
      (C.analytic_σ.fun_add (Good.theta_an h).slice) ?_
    filter_upwards [regular_diagonal h,RadialRicciData.ball_mem_nhds C.zero_mem] with y hy hm
    rw [radial_ricci_tensor,radial_conformal_ricci hy (ray_spray C hm) (ray_square C hm),
      C.ricci_radial y hm]
    simp only [phasePoint]
    ring
  rw [jet_trace ht,jet_add (ha.fun_sub hb) (ha.fun_mul ha),jet_sub ha hb,jet_product ha ha,
    jet_euler ha,he,sq]

set_option maxHeartbeats 600000 in
theorem ricci_series (C : RadialRicciData R g (inverse g) σ)
    (h : Good g κ φ (phasePoint 0).1)
    (he : jet (eulerF κ) = logRate F) (hF : coeff 0 F = 1) :
    covSeries (G g κ 1) (I g κ 1) (tfRicciField (G g κ 1) (I g κ 1)) = nullFwd F := by
  have hT : RegularT (ricciTensor g κ) (phasePoint 0).1 := fun i => h.data.traceFree (i 0) (i 1)
  exact covSeries_eq (T:=ricciTensor g κ) (B:=nullFwd F) C h hT he hF ((ricci_jet C h he).trans (weight_ricci hF).symm)

def scalarTensor (f : Point → ℝ) : TField 0 := fun _ => f

theorem scalar_series {f : Point → ℝ} {B : Series} (C : RadialRicciData R g (inverse g) σ)
    (h : Good g κ φ (phasePoint 0).1)
    (he : jet (eulerF κ) = logRate F) (hF : coeff 0 F = 1)
    (hf : AnalyticAt ℝ f 0) (hB : jet f = weight F 0 B) :
    covSeries (G g κ 1) (I g κ 1) (scalarTensor f) = B := by
  have hT : RegularT (fun _ => scalarTensor f) (phasePoint 0).1 := fun _ =>
    hf.comp (f:=@Prod.snd ℝ Point) (ContDiffAt.analyticAt (by fun_prop))
  apply covSeries_eq (T:=fun _ => scalarTensor f) (B:=B) C h hT he hF
  change jet (cfun (fun _ : Fin 0 → Fin 3 => f)) = _
  rwa [cfun_const]


end

end StationaryEnds.CanonicalJets
