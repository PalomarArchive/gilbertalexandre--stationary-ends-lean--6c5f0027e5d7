module

public import StationaryEnds.RadialReduction
public import StationaryEnds.Theorem1Full4D

/-!
# Analytic symbols of the Hansen recursion

Contract all free indices against a single tangent vector. Covariant
differentiation of these scalar symbols is the derivative along the
geodesic spray. A separate real parameter will vary the defining function.
-/

@[expose] public section

namespace StationaryEnds.Hansen

open Filter Topology Eikonal CoordinateHansen Full4D Matrix
open scoped ContDiff

noncomputable section

abbrev Base := ℝ × Point
abbrev Phase := Base × Point
abbrev Family := ℝ → Point → Eikonal.Mat
abbrev Scalar := ℝ → Point → ℝ

theorem sum_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {ι : Type}
    [Fintype ι] {f : ι → E → ℝ} (h : ∀ i, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y => ∑ i, f i y) x := by
  simpa only [Finset.sum_fn] using Finset.analyticAt_sum Finset.univ (fun i _ => h i)

theorem prod_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {ι : Type}
    [Fintype ι] {f : ι → E → ℝ} (h : ∀ i, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y => ∏ i, f i y) x := by
  simpa only [Finset.prod_fn] using Finset.analyticAt_prod Finset.univ (fun i _ => h i)

theorem deriv_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {x : E}
    {f : E → ℝ} {u : E → E} (hf : AnalyticAt ℝ f x) (hu : AnalyticAt ℝ u x) :
    AnalyticAt ℝ (fun y => fderiv ℝ f y (u y)) x :=
  ContDiffAt.analyticAt (hf.fderiv.contDiffAt.clm_apply hu.contDiffAt)

def Regular (f : Scalar) (b : Base) : Prop := AnalyticAt ℝ (fun z : Base => f z.1 z.2) b

theorem Regular.pderiv {f : Scalar} {b : Base} (h : Regular f b) (i : Fin 3) :
    Regular (fun t => pd i (f t)) b := by
  unfold Regular at *
  refine (deriv_an h (analyticAt_const (v := (0, Pi.single i 1)))).congr ?_
  filter_upwards [h.eventually_analyticAt] with y hy
  have hd := hy.differentiableAt.hasFDerivAt.comp y.2
    ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) y.2))
  change HasFDerivAt (f y.1) _ y.2 at hd
  rw [pd, hd.fderiv]
  rfl

structure AnalyticMetric (g h : Family) (b : Base) : Prop where
  metric : ∀ i j, Regular (fun t x => g t x i j) b
  inverse : ∀ i j, Regular (fun t x => h t x i j) b

variable {g h : Family} {b : Base} {z : Phase} {n : ℕ}

def RegularT (Q : ℝ → TField n) (b : Base) : Prop :=
  ∀ i, Regular (fun t => Q t i) b

namespace AnalyticMetric

theorem connection (M : AnalyticMetric g h b) (k i j : Fin 3) :
    Regular (fun t => christoffel (g t) (h t) k i j) b := by
  simp only [Regular, christoffel, chrAt, dMat, Matrix.of_apply]
  apply AnalyticAt.mul analyticAt_const
  apply sum_an
  intro l
  exact AnalyticAt.mul (M.inverse k l) (AnalyticAt.sub
    (AnalyticAt.add ((M.metric l j).pderiv i) ((M.metric l i).pderiv j)) ((M.metric i j).pderiv l))

theorem ric (M : AnalyticMetric g h b) (i j : Fin 3) :
    Regular (fun t => ricci (g t) (h t) i j) b := by
  unfold Regular ricci riemann
  apply sum_an
  intro k
  apply AnalyticAt.sub
  · apply AnalyticAt.add
    · exact AnalyticAt.sub ((M.connection k j i).pderiv k) ((M.connection k k i).pderiv j)
    · apply sum_an
      intro m
      exact AnalyticAt.mul (M.connection k k m) (M.connection m j i)
  · apply sum_an
    intro m
    exact AnalyticAt.mul (M.connection k j m) (M.connection m k i)

theorem scalar (M : AnalyticMetric g h b) :
    Regular (fun t => scalarCurv (g t) (h t)) b := by
  unfold Regular scalarCurv
  apply sum_an
  intro i
  apply sum_an
  intro j
  exact AnalyticAt.mul (M.inverse i j) (M.ric i j)

theorem traceFree (M : AnalyticMetric g h b) (i j : Fin 3) :
    Regular (fun t => tfRicci (g t) (h t) i j) b :=
  AnalyticAt.sub (M.ric i j) (AnalyticAt.mul (AnalyticAt.mul analyticAt_const M.scalar)
    (M.metric i j))

theorem cov {Q : ℝ → TField n} (M : AnalyticMetric g h b) (hQ : RegularT Q b) :
    RegularT (fun t => covDeriv (g t) (h t) (Q t)) b := by
  intro i
  unfold Regular covDeriv
  apply AnalyticAt.sub ((hQ _).pderiv _)
  apply sum_an
  intro a
  apply sum_an
  intro k
  exact AnalyticAt.mul (M.connection _ _ _) (hQ _)

theorem moment {f : Scalar} (M : AnalyticMetric g h b) (hf : Regular f b) (m : ℕ) :
    RegularT (fun t => ghTensor (g t) (h t) (f t) m) b := by
  match m with
  | 0 => exact fun _ => hf
  | 1 => exact M.cov (fun _ => hf)
  | k + 2 =>
    intro i
    rw [show (fun t => ghTensor (g t) (h t) (f t) (k + 2) i) = _ from
      funext fun t => congrFun (ghTensor.eq_3 _ _ _ _) i]
    exact AnalyticAt.sub (M.cov (M.moment hf (k + 1)) i)
      (AnalyticAt.mul analyticAt_const (AnalyticAt.mul (M.traceFree _ _) (M.moment hf k _)))

end AnalyticMetric

def symbol (Q : ℝ → TField n) (z : Phase) := symF (Q z.1.1) z.1.2 z.2

def curvature (g h : Family) (z : Phase) :=
  ∑ i, ∑ j, tfRicci (g z.1.1) (h z.1.1) i j z.1.2 * z.2 i * z.2 j

def normSq (g : Family) (z : Phase) := gqM (g z.1.1 z.1.2) z.2

def spray (g h : Family) (z : Phase) : Phase :=
  ((0, z.2), -chrV (g z.1.1) (h z.1.1) z.1.2 z.2)

def D (g h : Family) (H : Phase → ℝ) (z : Phase) := fderiv ℝ H z (spray g h z)

def dt (H : Phase → ℝ) (z : Phase) := fderiv ℝ H z ((1, 0), 0)

def P (g h : Family) (f : Scalar) (n : ℕ) : Phase → ℝ :=
  symbol (fun t => ghTensor (g t) (h t) (f t) n)

theorem Regular.lift {f : Scalar} (hf : Regular f z.1) :
    AnalyticAt ℝ (fun y : Phase => f y.1.1 y.1.2) z :=
  AnalyticAt.comp (f := Prod.fst) hf (ContDiffAt.analyticAt (by fun_prop))

theorem Regular.slice {f : Scalar} (hf : Regular f b) : AnalyticAt ℝ (f b.1) b.2 :=
  AnalyticAt.comp (f := fun x => (b.1, x)) hf (ContDiffAt.analyticAt (by fun_prop))

theorem RegularT.symbol_an {Q : ℝ → TField n} (hQ : RegularT Q z.1) :
    AnalyticAt ℝ (symbol Q) z := by
  unfold symbol symF
  apply sum_an
  intro i
  apply AnalyticAt.mul (hQ i).lift
  apply prod_an
  intro a
  exact ContDiffAt.analyticAt (by fun_prop)

theorem AnalyticMetric.curvature_an (M : AnalyticMetric g h z.1) :
    AnalyticAt ℝ (curvature g h) z := by
  unfold curvature
  apply sum_an
  intro i
  apply sum_an
  intro j
  exact ((M.traceFree i j).lift.mul (ContDiffAt.analyticAt (by fun_prop))).mul (ContDiffAt.analyticAt (by fun_prop))

theorem AnalyticMetric.normSq_an (M : AnalyticMetric g h z.1) :
    AnalyticAt ℝ (normSq g) z := by
  unfold normSq gqM
  apply sum_an
  intro i
  apply sum_an
  intro j
  exact ((M.metric i j).lift.mul (ContDiffAt.analyticAt (by fun_prop))).mul (ContDiffAt.analyticAt (by fun_prop))

theorem AnalyticMetric.spray_an (M : AnalyticMetric g h z.1) :
    AnalyticAt ℝ (spray g h) z := by
  unfold spray
  apply AnalyticAt.prod (ContDiffAt.analyticAt (by fun_prop))
  apply AnalyticAt.neg
  refine ContDiffAt.analyticAt (contDiffAt_pi.mpr fun k => ?_)
  apply AnalyticAt.contDiffAt
  unfold chrV
  apply sum_an
  intro i
  apply sum_an
  intro j
  exact ((M.connection k i j).lift.mul (ContDiffAt.analyticAt (by fun_prop))).mul (ContDiffAt.analyticAt (by fun_prop))

theorem d_an {H : Phase → ℝ} (M : AnalyticMetric g h z.1) (hH : AnalyticAt ℝ H z) :
    AnalyticAt ℝ (D g h H) z := deriv_an hH M.spray_an

theorem dt_an {H : Phase → ℝ} (hH : AnalyticAt ℝ H z) : AnalyticAt ℝ (dt H) z :=
  deriv_an hH analyticAt_const

theorem derivative_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Phase → E}
    (hH : DifferentiableAt ℝ H z) :
    HasDerivAt (fun t => H ((t, z.1.2), z.2)) (fderiv ℝ H z ((1, 0), 0)) z.1.1 :=
  hH.hasFDerivAt.comp_hasDerivAt z.1.1
    (((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _))

theorem tangent_x {H : Phase → ℝ} (hH : DifferentiableAt ℝ H z) (w : Point) :
    fderiv ℝ H z ((0, w), 0) = fderiv ℝ (fun x => H ((z.1.1, x), z.2)) z.1.2 w := by
  have hd := hH.hasFDerivAt.comp z.1.2
    (((hasFDerivAt_const z.1.1 z.1.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.1.2)).prodMk
      (hasFDerivAt_const z.2 z.1.2))
  exact (congrArg (fun L : Point →L[ℝ] ℝ => L w) hd.fderiv).symm

theorem tangent_v {H : Phase → ℝ} (hH : DifferentiableAt ℝ H z) (w : Point) :
    HasDerivAt (fun t : ℝ => H (z.1, z.2 + t • w)) (fderiv ℝ H z ((0, 0), w)) 0 := by
  let f : ℝ → Phase := fun t => (z.1, z.2 + t • w)
  have hf : HasDerivAt f ((0, 0), w) 0 := (hasDerivAt_const _ z.1).prodMk (by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z.2))
  have he : f 0 = z := by simp [f]
  have hh : DifferentiableAt ℝ H (f 0) := he.symm ▸ hH
  have hd := hh.hasFDerivAt.comp_hasDerivAt _ hf
  rw [he] at hd
  exact hd

theorem spray_split {H : Phase → ℝ} (hH : DifferentiableAt ℝ H z) :
    D g h H z = (∑ i, z.2 i * pd i (fun x => H ((z.1.1, x), z.2)) z.1.2) -
      fderiv ℝ H z ((0, 0), chrV (g z.1.1) (h z.1.1) z.1.2 z.2) := by
  rw [D, ← fderiv_apply_eq_sum_pd, ← tangent_x hH, ← map_sub]
  simp [spray, Prod.mk_sub_mk]

theorem D_symbol {Q : ℝ → TField n} (hQ : RegularT Q z.1) :
    D g h (symbol Q) z = symbol (fun t => covDeriv (g t) (h t) (Q t)) z := by
  have hd := hQ.symbol_an.differentiableAt
  have hv := (tangent_v hd (chrV (g z.1.1) (h z.1.1) z.1.2 z.2)).unique
    (hasDerivAt_symF_line (Q z.1.1) z.1.2 z.2 _)
  rw [spray_split hd, hv, symbol, symF_covDeriv]
  simp only [symbol, symF_pdF (fun i => (hQ i).slice.differentiableAt)]

theorem P_step {f : Scalar} (M : AnalyticMetric g h z.1) (hf : Regular f z.1) (n : ℕ) :
    P g h f (n + 1) z = D g h (P g h f n) z -
      ghCoef n * curvature g h z * P g h f (n - 1) z := by
  unfold P
  rw [D_symbol (M.moment hf n)]
  cases n with
  | zero => simp [ghCoef, ghTensor]
  | succ m =>
    rw [symbol, ghTensor, symF_sub_mul, symF_ricciMul]
    simp only [curvature, symbol, mul_assoc]
    rfl

theorem symbol_euler {Q : ℝ → TField n} (hQ : RegularT Q z.1) :
    fderiv ℝ (symbol Q) z ((0, 0), z.2) = n * symbol Q z := by
  have he : (fun t : ℝ => symbol Q (z.1, z.2 + t • z.2)) =
      fun t => (1 + t) ^ n * symbol Q z := by
    funext t
    have ht : z.2 + t • z.2 = (1 + t) • z.2 := by rw [add_smul, one_smul]
    simp only [ht, symbol, symF, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := tangent_v hQ.symbol_an.differentiableAt z.2
  rw [he] at h
  simpa using h.unique ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow n).mul_const (symbol Q z))

theorem D_normSq (M : AnalyticMetric g h z.1)
    (hi : g z.1.1 z.1.2 * h z.1.1 z.1.2 = 1)
    (hs : (g z.1.1 z.1.2)ᵀ = g z.1.1 z.1.2) : D g h (normSq g) z = 0 := by
  let G := g z.1.1
  let H := h z.1.1
  let v := z.2
  let x := z.1.2
  have hgd : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) x :=
    fun a b => (M.metric a b).slice.differentiableAt
  have hdG : ∀ a, pd a (fun y => gqM (G y) v) x =
      ∑ b, ∑ c, pd a (fun y => G y b c) x * v b * v c := fun a => by
    unfold gqM
    rw [pd_sum (f := fun b y => ∑ c, G y b c * v b * v c) _
      (fun b _ => DifferentiableAt.fun_sum fun c _ => ((hgd b c).mul_const _).mul_const _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pd_sum (f := fun c y => G y b c * v b * v c) _
      (fun c _ => ((hgd b c).mul_const _).mul_const _)]
    exact Finset.sum_congr rfl fun c _ => by
      rw [pd_mul_const ((hgd b c).mul_const _), pd_mul_const (hgd b c)]
  have hsym : ∀ a b, G x a b = G x b a := fun a b => symm_apply_of_transpose hs a b
  have hsplit : ∑ a, ∑ b, G x a b * (chrV G H x v a * v b + v a * chrV G H x v b) =
      2 * ∑ b, ∑ c, G x b c * v b * chrV G H x v c := by
    have hswap : ∑ a, ∑ b, G x a b * (chrV G H x v a * v b) =
        ∑ b, ∑ c, G x b c * v b * chrV G H x v c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [hsym]; ring
    simp only [mul_add, Finset.sum_add_distrib, hswap]
    rw [two_mul]
    congr 1
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have hd := M.normSq_an.differentiableAt
  have hv := (tangent_v hd (chrV G H x v)).unique (hasDerivAt_gqM_line (G x) v _)
  rw [spray_split hd, hv, hsplit, metric_compat_sym G H hi, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·) (hdG i)

end

end StationaryEnds.Hansen
