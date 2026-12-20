module

public import StationaryEnds.CompletionRicci

/-!
# The first jets of an analytic conformal completion

Only the value of the metric at the added point is fixed in the chart. The pure-trace part of the physical Ricci equation determines an
analytic extension of |dΩ|²/(4Ω). Differentiating the regular equation then
forces the third covariant derivative of Ω to vanish, by symmetry at a critical point.
This produces all the inputs to the eikonal germ construction.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Unrestricted Matrix

noncomputable section

variable {Ω : Point → ℝ} {g : Point → Mat} {S : Fin 3 → Fin 3 → Point → ℝ}

def inverse (g : Point → Mat) (x : Point) : Mat := (g x)⁻¹

/-- A chart with orthonormal frame at the added point, before solving for a new gauge. -/
structure Chart (Ω : Point → ℝ) (g : Point → Mat) : Prop where
  metric : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0
  symm : ∀ᶠ x in 𝓝 (0 : Point), (g x)ᵀ = g x
  base : g 0 = 1
  an : AnalyticAt ℝ Ω 0
  pos : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < Ω x
  value : Ω 0 = 0
  grad : ∀ i, pd i Ω 0 = 0
  second : ∀ i j, pd i (pd j Ω) 0 = 2 * (1 : Mat) i j

namespace Chart

theorem inv_base (C : Chart Ω g) : inverse g 0 = 1 := by simp [inverse, C.base]

theorem inv_an (C : Chart Ω g) (i j : Fin 3) :
    AnalyticAt ℝ (fun x => inverse g x i j) 0 :=
  Theorem1.analyticAt_inv_entry C.metric (C.base.symm ▸ isUnit_one) i j

theorem c3 (C : Chart Ω g) : MetricC3 g (inverse g) 0 where
  smooth i j := (C.metric i j).contDiffAt
  smoothInv i j := (C.inv_an i j).contDiffAt
  symm := C.symm
  inv := by
    have h := (Theorem1.analyticAt_det3 C.metric).continuousAt.eventually_ne
      (show (g 0).det ≠ 0 by simp [C.base])
    exact h.mono fun x hx => Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hx)

theorem d_inv (C : Chart Ω g) (a i j : Fin 3) :
    pd a (fun x => inverse g x i j) 0 = -pd a (fun x => g x i j) 0 := by
  have hd := C.c3.metricNear.dMat_inv a
  rw [C.inv_base, Matrix.one_mul, Matrix.mul_one] at hd
  exact congrArg (fun M : Mat => M i j) hd

theorem chr_base (C : Chart Ω g) (a i j : Fin 3) : christoffel g (inverse g) a i j 0 =
    1 / 2 * (pd i (fun y => g y a j) 0 + pd j (fun y => g y a i) 0 -
      pd a (fun y => g y i j) 0) := by
  simp [christoffel_eq, C.inv_base, Matrix.one_apply]

theorem chr_an (C : Chart Ω g) (k i j : Fin 3) :
    AnalyticAt ℝ (christoffel g (inverse g) k i j) 0 := by
  rw [christoffel_eq]
  exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ =>
    (C.inv_an k l).mul (((analyticAt_pd (C.metric l j) i).add
      (analyticAt_pd (C.metric l i) j)).sub (analyticAt_pd (C.metric i j) l)))

theorem ric_an (C : Chart Ω g) (i j : Fin 3) :
    AnalyticAt ℝ (ricci g (inverse g) i j) 0 := by
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (((analyticAt_pd (C.chr_an k j i) k).sub (analyticAt_pd (C.chr_an k k i) j)).add
      (Finset.analyticAt_fun_sum _ fun m _ => (C.chr_an k k m).mul (C.chr_an m j i))).sub
      (Finset.analyticAt_fun_sum _ fun m _ => (C.chr_an k j m).mul (C.chr_an m k i))

theorem hess_an (C : Chart Ω g) (i j : Fin 3) :
    AnalyticAt ℝ (hessian Ω g (inverse g) i j) 0 :=
  (analyticAt_pd (analyticAt_pd C.an j) i).sub
    (Finset.analyticAt_fun_sum _ fun k _ => (C.chr_an k i j).mul (analyticAt_pd C.an k))

theorem lap_an (C : Chart Ω g) : AnalyticAt ℝ (lap Ω g (inverse g)) 0 :=
  Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (C.inv_an i j).mul (C.hess_an i j)

theorem hess_zero (C : Chart Ω g) (i j : Fin 3) :
    hessian Ω g (inverse g) i j 0 = 2 * (1 : Mat) i j := by
  simp only [hessian, C.second, C.grad, mul_zero, Finset.sum_const_zero, sub_zero]

theorem lap_zero (C : Chart Ω g) : lap Ω g (inverse g) 0 = 6 := by
  norm_num [lap, C.inv_base, C.hess_zero, Matrix.one_apply]

theorem d_hess_base (C : Chart Ω g) (a i j : Fin 3) :
    pd a (hessian Ω g (inverse g) i j) 0 =
      pd a (pd i (pd j Ω)) 0 - 2 * christoffel g (inverse g) a i j 0 := by
  let t (k : Fin 3) (x : Point) := christoffel g (inverse g) k i j x * pd k Ω x
  have ht (k : Fin 3) (_ : k ∈ Finset.univ) : DifferentiableAt ℝ (t k) 0 :=
    ((C.chr_an k i j).mul (analyticAt_pd C.an k)).differentiableAt
  unfold hessian
  rw [pd_sub (analyticAt_pd (analyticAt_pd C.an j) i).differentiableAt
    (DifferentiableAt.fun_sum ht), pd_sum _ ht]
  have hz (k : Fin 3) : pd a (t k) 0 =
      christoffel g (inverse g) k i j 0 * (2 * (1 : Mat) a k) := by
    unfold t
    rw [pd_mul (C.chr_an k i j).differentiableAt (analyticAt_pd C.an k).differentiableAt,
      C.grad, C.second, mul_zero, zero_add]
  simp [hz, Matrix.one_apply]
  ring

/-- At a critical point the third covariant derivative is symmetric. Here
`D²Ω = 2g` at that point, so its correction term is simply `-2∂g`. -/
theorem d_hess_symm (C : Chart Ω g) (a i j : Fin 3) :
    pd a (hessian Ω g (inverse g) i j) 0 - 2 * pd a (fun x => g x i j) 0 =
    pd i (hessian Ω g (inverse g) a j) 0 - 2 * pd i (fun x => g x a j) 0 := by
  have hs : pd j (fun x => g x a i) 0 = pd j (fun x => g x i a) 0 :=
    congrArg (fun M : Mat => M i a) (C.c3.metricNear.dMat_symm j)
  rw [C.d_hess_base, C.d_hess_base, C.chr_base, C.chr_base, hs,
    pd_comm (analyticAt_pd C.an j).contDiffAt a i]
  ring

end Chart

/-- Raise the vanishing order from that of every coordinate derivative. -/
theorem isO_succ_of_pd {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    {n : ℕ} (h : ∀ i, IsO (pd i f) n) : IsO f (n + 1) := by
  rw [isO_iff_jets hf]
  intro k hk
  ext v
  cases k with
  | zero => rw [iteratedFDeriv_zero_apply, h0]; rfl
  | succ k =>
    rw [iteratedFDeriv_succ_apply_right]
    let L := iteratedFDeriv ℝ k (fderiv ℝ f) 0 (Fin.init v)
    have hL (i : Fin 3) : L (Pi.single i 1) = 0 := by
      let e := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Point)
      have he := (isO_iff_jets (analyticAt_pd hf i)).mp (h i) k (by omega)
      change iteratedFDeriv ℝ k (e ∘ fderiv ℝ f) 0 = 0 at he
      rw [e.iteratedFDeriv_comp_left (hf.fderiv.contDiffAt (n := k)) le_rfl] at he
      exact congrArg (fun T => T (Fin.init v)) he
    have hv : v (Fin.last k) = ∑ i, v (Fin.last k) i • (Pi.single i (1 : ℝ) : Point) := by
      funext i; simp [Pi.single_apply]
    change L (v (Fin.last k)) = 0
    rw [hv, map_sum]
    simp [hL]

/-- The regular extension of Ω Ric(Ω⁻² g) supplied by the orbit stress tensor. -/
structure Source (Ω : Point → ℝ) (g : Point → Mat) (S : Fin 3 → Fin 3 → Point → ℝ)
    : Prop extends Chart Ω g where
  analytic : ∀ i j, AnalyticAt ℝ (S i j) 0
  zero : ∀ i j, S i j 0 = 0
  first : ∀ a i j, pd a (S i j) 0 = 0
  eqn : ∀ᶠ x in 𝓝[≠] (0 : Point), ∀ i j,
    S i j x = Ω x * ricci (confMetric (factor Ω) g) (confInv (factor Ω) (inverse g)) j i x

/-- Read the pure-trace coefficient off a diagonal component nonsingular at the origin. -/
def tracePart (Ω : Point → ℝ) (g : Point → Mat) (S : Fin 3 → Fin 3 → Point → ℝ)
    (x : Point) : ℝ :=
  (S 0 0 x - Ω x * ricci g (inverse g) 0 0 x - hessian Ω g (inverse g) 0 0 x) / g x 0 0

def quotient (Ω : Point → ℝ) (g : Point → Mat) (S : Fin 3 → Fin 3 → Point → ℝ)
    (x : Point) : ℝ :=
  1 / 8 * (lap Ω g (inverse g) x - tracePart Ω g S x)

def remainder (Ω : Point → ℝ) (g : Point → Mat) (x : Point) (i : Fin 3) : ℝ :=
  1 / 2 * (∑ j, inverse g x i j * pd j Ω x) - x i

namespace Source

theorem trace_an (D : Source Ω g S) : AnalyticAt ℝ (tracePart Ω g S) 0 :=
  (((D.analytic 0 0).sub (D.an.mul (D.ric_an 0 0))).sub (D.hess_an 0 0)).div (D.metric 0 0)
    (by simp [D.base])

theorem trace_zero (D : Source Ω g S) : tracePart Ω g S 0 = -2 := by
  simp [tracePart, D.zero, D.value, D.base, D.hess_zero]

theorem quotient_an (D : Source Ω g S) : AnalyticAt ℝ (quotient Ω g S) 0 :=
  analyticAt_const.mul (D.lap_an.sub D.trace_an)

theorem quotient_zero (D : Source Ω g S) : quotient Ω g S 0 = 1 := by
  rw [quotient, D.lap_zero, D.trace_zero]
  norm_num

theorem regular (D : Source Ω g S) :
    ∀ᶠ x in 𝓝 (0 : Point),
      (4 * Ω x * quotient Ω g S x = energy Ω (inverse g) x) ∧
      ∀ i j, S i j x = Ω x * ricci g (inverse g) j i x + hessian Ω g (inverse g) i j x +
        tracePart Ω g S x * g x i j := by
  have hg : ∀ᶠ x in 𝓝 (0 : Point), g x 0 0 ≠ 0 :=
    (D.metric 0 0).continuousAt.eventually_ne (by simp [D.base])
  filter_upwards [D.c3.eventually, D.an.eventually_analyticAt, hg,
    eventually_nhdsWithin_iff.mp (D.pos.and D.eqn)] with x hm ha hg h
  by_cases hx : x = 0
  · subst x
    simp [D.value, D.zero, energy, D.grad, D.hess_zero, D.trace_zero, D.base]
  obtain ⟨hp, he⟩ := h hx
  have hn := hp.ne'
  have ht : tracePart Ω g S x = lap Ω g (inverse g) x - 2 * energy Ω (inverse g) x / Ω x := by
    rw [tracePart, he, conformal_ricci hm ha hn]
    apply (div_eq_iff hg).mpr
    ring
  constructor
  · rw [quotient, ht]
    field_simp
    ring
  · intro i j
    rw [he, conformal_ricci hm ha hn, ht]

theorem third_trace (D : Source Ω g S) (a i j : Fin 3) :
    pd a (hessian Ω g (inverse g) i j) 0 - 2 * pd a (fun x => g x i j) 0 +
    pd a (tracePart Ω g S) 0 * (1 : Mat) i j = 0 := by
  have h : S i j =ᶠ[𝓝 0] fun x =>
      Ω x * ricci g (inverse g) j i x + hessian Ω g (inverse g) i j x +
      tracePart Ω g S x * g x i j := D.regular.mono fun _ hx => hx.2 i j
  have hd := pd_congr h a
  have h1 := D.an.differentiableAt.fun_mul (D.ric_an j i).differentiableAt
  have h2 := (D.hess_an i j).differentiableAt
  have h3 := D.trace_an.differentiableAt.fun_mul (D.metric i j).differentiableAt
  rw [D.first, pd_add (h1.fun_add h2) h3, pd_add h1 h2,
    pd_mul D.an.differentiableAt (D.ric_an j i).differentiableAt,
    pd_mul D.trace_an.differentiableAt (D.metric i j).differentiableAt,
    D.grad, D.value, D.trace_zero, D.base] at hd
  linarith

theorem d_trace_zero (D : Source Ω g S) (a : Fin 3) : pd a (tracePart Ω g S) 0 = 0 := by
  obtain ⟨i, hi⟩ := exists_ne a
  have h := D.third_trace a i i
  have h' := D.third_trace i a i
  rw [D.d_hess_symm] at h
  simp [hi.symm] at h h'
  linarith

theorem d_hess (D : Source Ω g S) (a i j : Fin 3) :
    pd a (hessian Ω g (inverse g) i j) 0 = 2 * pd a (fun x => g x i j) 0 := by
  have h := D.third_trace a i j
  rw [D.d_trace_zero] at h
  linarith

theorem third_zero (D : Source Ω g S) (hn : ∀ a i j, pd a (fun x => g x i j) 0 = 0)
    (a i j : Fin 3) : pd a (pd i (pd j Ω)) 0 = 0 := by
  have h := D.d_hess a i j
  rw [D.d_hess_base, D.chr_base] at h
  simpa [hn] using h

theorem d_lap_zero (D : Source Ω g S) (a : Fin 3) : pd a (lap Ω g (inverse g)) 0 = 0 := by
  let t (i j : Fin 3) (x : Point) := inverse g x i j * hessian Ω g (inverse g) i j x
  have ht (i j : Fin 3) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (t i j) 0 :=
    ((D.inv_an i j).mul (D.hess_an i j)).differentiableAt
  have ht' (i : Fin 3) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun x => ∑ j, t i j x) 0 := DifferentiableAt.fun_sum (ht i)
  unfold lap
  rw [pd_sum _ ht']
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pd_sum _ (ht i)]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold t
  rw [pd_mul (D.inv_an i j).differentiableAt (D.hess_an i j).differentiableAt,
    D.d_hess, D.d_inv, D.hess_zero, D.inv_base]
  ring

theorem d_quotient_zero (D : Source Ω g S) (a : Fin 3) : pd a (quotient Ω g S) 0 = 0 := by
  unfold quotient
  rw [pd_const_mul (D.lap_an.differentiableAt.fun_sub D.trace_an.differentiableAt),
    pd_sub D.lap_an.differentiableAt D.trace_an.differentiableAt, D.d_lap_zero, D.d_trace_zero]
  ring

private theorem coord_an (i : Fin 3) : AnalyticAt ℝ (fun x : Point => x i) 0 :=
  (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).analyticAt _

private theorem order_of_second (D : Source Ω g S) {n : ℕ}
    (h : ∀ j k, IsO (fun x => pd j (pd k Ω) x - 2 * (1 : Mat) j k) n) :
    IsO (fun x => Ω x - radS x) (n + 2) := by
  refine isO_succ_of_pd (f := fun y => Ω y - radS y) (D.an.sub analyticAt_radS) (by simp [D.value, radS]) fun k => ?_
  have h1 : IsO (fun x => pd k Ω x - 2 * x k) (n + 1) := by
    refine isO_succ_of_pd (f := fun y => pd k Ω y - 2 * y k)
      ((analyticAt_pd D.an k).sub (analyticAt_const.mul (coord_an k)))
      (by simp [D.grad]) fun j => ?_
    refine (h j k).congr ?_
    filter_upwards [(analyticAt_pd D.an k).eventually_analyticAt] with x hx
    rw [pd_sub hx.differentiableAt ((differentiableAt_coord k x).const_mul 2),
      pd_const_mul (differentiableAt_coord k x), pd_coord, Matrix.one_apply]
    simp [eq_comm]
  refine h1.congr ?_
  filter_upwards [D.an.eventually_analyticAt, analyticAt_radS.eventually_analyticAt] with x hx hr
  rw [pd_sub hx.differentiableAt hr.differentiableAt,
    show radS = sqR from funext radS_eq_sqR, pd_sqR]

theorem quotient_order (D : Source Ω g S) : IsO (fun x => 1 - quotient Ω g S x) 2 := by
  refine isO_two_of_zero_jet (analyticAt_const.sub D.quotient_an) (by simp [D.quotient_zero]) ?_
  intro a
  rw [pd_sub (differentiableAt_const _) D.quotient_an.differentiableAt, pd_const_fun,
    D.d_quotient_zero]
  simp

end Source

namespace Chart

theorem remainder_an (D : Chart Ω g) (i : Fin 3) :
    AnalyticAt ℝ (fun x => remainder Ω g x i) 0 :=
  (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ =>
    (D.inv_an i j).mul (analyticAt_pd D.an j))).sub (Source.coord_an i)

theorem remainder_order (D : Chart Ω g) (i : Fin 3) :
    IsO (fun x => remainder Ω g x i) 2 := by
  refine isO_two_of_zero_jet (D.remainder_an i) (by simp [remainder, D.grad]) ?_
  intro a
  let t (j : Fin 3) (x : Point) := inverse g x i j * pd j Ω x
  have ht (j : Fin 3) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (t j) 0 :=
    (D.inv_an i j).differentiableAt.fun_mul (analyticAt_pd D.an j).differentiableAt
  have hd (j : Fin 3) : pd a (t j) 0 = (1 : Mat) i j * (2 * (1 : Mat) a j) := by
    unfold t
    rw [pd_mul (D.inv_an i j).differentiableAt (analyticAt_pd D.an j).differentiableAt,
      D.grad, D.second, D.inv_base, mul_zero, zero_add]
  unfold remainder
  rw [pd_sub ((DifferentiableAt.fun_sum ht).const_mul _) (differentiableAt_coord i _),
    pd_const_mul (DifferentiableAt.fun_sum ht), pd_sum _ ht, pd_coord]
  simp only [hd, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [eq_comm (a := a)]
  ring

end Chart

namespace Source

theorem remainder_an (D : Source Ω g S) (i : Fin 3) :
    AnalyticAt ℝ (fun x => remainder Ω g x i) 0 := D.toChart.remainder_an i

theorem remainder_order (D : Source Ω g S) (i : Fin 3) :
    IsO (fun x => remainder Ω g x i) 2 := D.toChart.remainder_order i

theorem third_order (D : Source Ω g S) : IsO (fun x => Ω x - radS x) 3 :=
  D.order_of_second (n := 1) fun j k =>
    isO_one_of_eq_zero ((analyticAt_pd (analyticAt_pd D.an k) j).sub analyticAt_const)
      (by simp [D.second])

/-- In coordinates normal to first order the cubic term of Ω vanishes. -/
theorem fourth_order (D : Source Ω g S) (hn : ∀ a i j, pd a (fun x => g x i j) 0 = 0) :
    IsO (fun x => Ω x - radS x) 4 := by
  refine D.order_of_second (n := 2) fun j k => ?_
  have ha := analyticAt_pd (analyticAt_pd D.an k) j
  refine isO_two_of_zero_jet (ha.sub analyticAt_const) (by simp [D.second]) ?_
  intro a
  rw [pd_sub ha.differentiableAt (differentiableAt_const _), D.third_zero hn, pd_const_fun]
  simp

/-- Discharge every geometric hypothesis of the analytic contraction and uniqueness results. -/
theorem normal_data (D : Source Ω g S) :
    NormalData Ω (quotient Ω g S) (remainder Ω g) (inverse g) where
  hΩ := D.an
  hQ := D.quotient_an
  hB := D.remainder_an
  hH := D.inv_an
  jetΩ := (vanishes_iff_isO (D.an.sub analyticAt_radS)).mpr D.third_order
  jetQ := (vanishes_iff_isO (analyticAt_const.sub D.quotient_an)).mpr D.quotient_order
  jetB i := (vanishes_iff_isO (D.remainder_an i)).mpr (D.remainder_order i)
  H0 := D.inv_base
  identities := by
    filter_upwards [D.regular, D.an.eventually_analyticAt, D.c3.eventually] with x h hx hg
    simp only [pdiff_eq_pd_of_differentiableAt hx.differentiableAt]
    refine ⟨h.1, fun i => ?_, fun i j => ?_⟩
    · rw [remainder]; ring
    · exact congrArg (fun M : Mat => M j i) hg.metricNear.inv_symm

end Source

end

end StationaryEnds.Eikonal
