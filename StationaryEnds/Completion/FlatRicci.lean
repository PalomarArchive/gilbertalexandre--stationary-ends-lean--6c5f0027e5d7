module

public import StationaryEnds.Completion.GlobalAsymptotics
public import StationaryEnds.HarmonicRicciExact

/-! # Curvature in the asymptotic chart

The product of the squared radius with every Ricci component tends to
zero. This is a consequence of two scaled derivatives of the metric,
without an assumption on the rate of the metric or its inverse.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic HarmonicRicci Matrix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- A scalar tends to zero after multiplication by the indicated
nonnegative integer power of the physical radius. -/
def Small (p : ℕ) (u : Scalar) : Prop :=
  Tendsto (fun x => ‖x‖ ^ p * u x) ADM.infinity (𝓝 0)

namespace Small

variable {p q : ℕ} {u v : Scalar}

theorem congr (hu : Small p u) (he : u =ᶠ[ADM.infinity] v) : Small p v :=
  Tendsto.congr' (he.mono fun _ e => congrArg (fun r => _ * r) e) hu

theorem add (hu : Small p u) (hv : Small p v) : Small p (fun x => u x + v x) := by
  simpa only [Small,mul_add,add_zero] using
    (show Tendsto _ _ _ from hu).add (show Tendsto _ _ _ from hv)

theorem sub (hu : Small p u) (hv : Small p v) : Small p (fun x => u x - v x) := by
  simpa only [Small,mul_sub,sub_zero] using
    (show Tendsto _ _ _ from hu).sub (show Tendsto _ _ _ from hv)

theorem neg (hu : Small p u) : Small p (fun x => -u x) := by
  simpa only [Small,mul_neg,neg_zero] using (show Tendsto _ _ _ from hu).neg

theorem mul (hu : Small p u) (hv : Small q v) :
    Small (p+q) (fun x => u x * v x) := by
  unfold Small at *
  simpa only [pow_add,mul_mul_mul_comm (‖_‖ ^ p) (‖_‖ ^ q),zero_mul] using hu.mul hv

theorem mul_left (hu : Small p u) {a : ℝ} (hv : Tendsto v ADM.infinity (𝓝 a)) :
    Small p (fun x => v x * u x) := by
  unfold Small at *
  simpa only [mul_left_comm (‖_‖ ^ p),mul_zero] using hv.mul hu

theorem mul_right (hu : Small p u) {a : ℝ} (hv : Tendsto v ADM.infinity (𝓝 a)) :
    Small p (fun x => u x * v x) := by
  unfold Small at *
  simpa only [← mul_assoc,zero_mul] using hu.mul hv

theorem const_mul (hu : Small p u) (a : ℝ) : Small p (fun x => a * u x) :=
  hu.mul_left tendsto_const_nhds

theorem sum {ι : Type*} [Fintype ι] {f : ι → Scalar} (h : ∀ i, Small p (f i)) :
    Small p (fun x => ∑ i, f i x) := by
  unfold Small at *
  simp only [Finset.mul_sum]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)

theorem of_norm {f : Scalar} (hf : ∀ᶠ x in ADM.infinity, |u x| ≤ f x)
    (h : Tendsto (fun x => ‖x‖ ^ p * f x) ADM.infinity (𝓝 0)) : Small p u := by
  apply squeeze_zero_norm' _ h
  filter_upwards [hf] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

end Small

namespace FlatChart

variable {Q : MetricField} (h : FlatChart Q)
include h

theorem positive : ∀ᶠ y in ADM.infinity, (Q y).PosDef := by
  have hc (i j : Fin 3) : ∀ᶠ y in ADM.infinity, |Q y i j - (1:Mat3) i j| ≤ 1/6 :=
    ((Metric.tendsto_nhds.mp (h.tends i j)) (1/6) (by norm_num)).mono
      fun _ hy => by simpa only [Real.dist_eq] using hy.le
  filter_upwards [h.symmetric, eventually_all.mpr fun i => eventually_all.mpr (hc i)]
    with y hy1 hy2 using posDef_of_near_one hy1 hy2

theorem inverse_tends (i j : Fin 3) :
    Tendsto (fun y => (Q y)⁻¹ i j) ADM.infinity (𝓝 ((1:Mat3) i j)) := by
  have ht : Tendsto Q ADM.infinity (𝓝 (1:Mat3)) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr (h.tends k)
  have hc : ContinuousAt Inv.inv (1:Mat3) := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    exact NormedRing.inverse_continuousAt (1 : ℝˣ)
  have hi : Tendsto (fun y => (Q y)⁻¹) ADM.infinity (𝓝 (1:Mat3)) := by
    simpa only [inv_one, Function.comp_def] using hc.tendsto.comp ht
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi i) j

theorem regular :
    ∀ᶠ y in ADM.infinity, MetricC3 (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (vec y) := by
  filter_upwards [h.smooth, ADM.eventually_local h.positive, ADM.eventually_local h.symmetric]
    with y hy hp hs
  apply metricC3_inCoords (G:=Q) (I:=fun x => (Q x)⁻¹)
  · exact fun i j => (hy i j).of_le (by norm_num)
  · exact hp.mono fun _ hx => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne')
  · exact hs

theorem first (a i j : Fin 3) : Small 1 (metricD Q a i j) := by
  apply Small.of_norm _ (h.derivatives i j 1)
  filter_upwards with y
  rw [norm_iteratedFDeriv_one,fderiv_sub_const,metricD,dd]
  simpa only [Real.norm_eq_abs,norm_ev,mul_one] using
    (fderiv ℝ (fun x => Q x i j) y).le_opNorm (ev a)

theorem second (a b i j : Fin 3) : Small 2 (dd a (metricD Q b i j)) := by
  apply Small.of_norm _ (h.derivatives i j 2)
  filter_upwards [h.smooth] with y hy
  change |dd a (dd b (fun x => Q x i j)) y| ≤ _
  rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,
    dd_dd_eq ((hy i j).of_le (by norm_num)),show
      (fderiv ℝ (fun x => Q x i j - (1:Mat3) i j)) = fderiv ℝ (fun x => Q x i j) from
        funext fun _ => fderiv_sub_const _]
  simpa only [Real.norm_eq_abs,norm_ev,mul_one] using
    (fderiv ℝ (fderiv ℝ (fun x => Q x i j)) y).le_opNorm₂ (ev a) (ev b)

theorem connection_small (k i j : Fin 3) :
    Small 1 (connection Q (fun x => (Q x)⁻¹) k i j) := by
  unfold connection
  apply Small.const_mul
  apply Small.sum
  intro a
  exact (((h.first i a j).add (h.first j a i)).sub (h.first a i j)).mul_left
    (h.inverse_tends k a)

private theorem jet1 (a i j : Fin 3) :
    Small 1 (fun x => jD (inCoords Q) (vec x) a i j) := by
  simpa only [jD,dMat_inCoords,coordMap_vec] using h.first a i j

private theorem jet2 (a b i j : Fin 3) :
    Small 2 (fun x => jD2 (inCoords Q) (vec x) a b i j) := by
  apply (h.second a b i j).congr
  filter_upwards with x
  change _ = pd a (pd b (inCoords (fun y => Q y i j))) (vec x)
  rw [pd_inCoords,pd_inCoords]
  rfl

private theorem dinv (a i j : Fin 3) :
    Small 1 (fun x => dInvG (jH (inCoords (fun x => (Q x)⁻¹)) (vec x))
      (jD (inCoords Q) (vec x)) a i j) := by
  unfold dInvG
  apply Small.neg
  apply Small.sum
  intro k
  apply Small.sum
  intro l
  exact ((h.jet1 a k l).mul_left (h.inverse_tends i k)).mul_right (h.inverse_tends l j)

private theorem dchr (a k i j : Fin 3) :
    Small 2 (fun x => dchrG (jH (inCoords (fun x => (Q x)⁻¹)) (vec x))
      (jD (inCoords Q) (vec x)) (jD2 (inCoords Q) (vec x)) a k i j) := by
  simp only [dchrG,smul_eq_mul]
  apply Small.const_mul
  apply Small.sum
  intro l
  apply Small.add
  · exact (h.dinv a k l).mul (((h.jet1 i l j).add (h.jet1 j l i)).sub (h.jet1 l i j))
  · exact (((h.jet2 a i l j).add (h.jet2 a j l i)).sub (h.jet2 a l i j)).mul_left
      (h.inverse_tends k l)

private theorem chr (k i j : Fin 3) :
    Small 1 (fun x => chrG (jH (inCoords (fun x => (Q x)⁻¹)) (vec x))
      (jD (inCoords Q) (vec x)) k i j) := by
  simp only [chrG,smul_eq_mul,jH,jD,dMat_inCoords,coordMap_vec]
  exact h.connection_small k i j

/-- The Ricci tensor satisfies the little-oh bound at order two. -/
theorem ricci_small (i j : Fin 3) :
    Small 2 (fun x => ricci (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) i j (vec x)) := by
  have hp : Small 2 (fun x => ricG (jH (inCoords (fun x => (Q x)⁻¹)) (vec x))
      (jD (inCoords Q) (vec x)) (jD2 (inCoords Q) (vec x)) i j) := by
    unfold ricG
    apply Small.sum
    intro k
    apply Small.sub
    · apply Small.add
      · exact (h.dchr k k j i).sub (h.dchr j k k i)
      · apply Small.sum
        intro m
        exact (h.chr k k m).mul (h.chr m j i)
    · apply Small.sum
      intro m
      exact (h.chr k j m).mul (h.chr m k i)
  apply hp.congr
  filter_upwards [h.regular] with x hx
  exact (ricci_eq_ricG
    ⟨fun a b => (hx.smooth a b).of_le (by norm_num),
      fun a b => (hx.smoothInv a b).differentiableAt (by norm_num), hx.inv,hx.symm⟩ i j).symm

end FlatChart

end StationaryEnds.Completion.Coupled.Ernst
