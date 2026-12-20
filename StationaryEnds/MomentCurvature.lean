module

public import StationaryEnds.MomentConnection

/-!
# Variation of the trace-free Ricci symbol

The conformal Ricci identity produces a Hessian and a pure trace. Keeping
the coefficient of the trace analytic allows differentiating the relation
as many times as the moment recursion requires.
-/

@[expose] public section

namespace StationaryEnds.Hansen

open Filter Topology Eikonal CoordinateHansen Full4D Matrix
open scoped ContDiff

noncomputable section

open Unrestricted

variable {g : Point → Eikonal.Mat} {Ω κ φ : Point → ℝ} {t : ℝ} {z : Phase} {b : Base}

def covector (κ : Point → ℝ) : ℝ → TField 1 := fun _ i => pd (i 0) κ

theorem covector_symbol (κ : Point → ℝ) : symbol (covector κ) = a κ := by
  funext y
  unfold symbol a symF
  rw [sum_fun_succ, fderiv_apply_eq_sum_pd]
  simp only [covector, Fin.cons_zero, prod_cons, Fin.prod_univ_zero, mul_one, Fintype.sum_unique]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Good.covector_reg (A : Good g κ φ b) : RegularT (covector κ) b := by
  intro i
  exact (analyticAt_pd A.k (i 0)).comp (f := @Prod.snd ℝ Point)
    (ContDiffAt.analyticAt (by fun_prop))

theorem D_a (A : Good g κ φ z.1) (p q : Family) :
    D p q (a κ) z = ∑ i, ∑ j, hessian κ (p z.1.1) (q z.1.1) i j z.1.2 * z.2 i * z.2 j := by
  rw [← covector_symbol, D_symbol A.covector_reg, symbol, symF, sum_fun_succ]
  simp only [sum_fun_succ, Fin.cons_zero, Fin.tail_cons, prod_cons,
    Fin.prod_univ_zero, mul_one, Fintype.sum_unique, covDeriv, covector, show (default : Fin 1) = 0 by rfl,
    Function.update_self, hessian]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def theta (g : Point → Eikonal.Mat) (κ : Point → ℝ) : Scalar := fun t x =>
  -(1 / 3) * scalarCurv (G g κ t) (I g κ t) x * c κ t x -
    (t * lap κ g (inverse g) x + t ^ 2 * energy κ (inverse g) x)

theorem Good.hess_an (A : Good g κ φ b) (i j : Fin 3) :
    AnalyticAt ℝ (hessian κ g (inverse g) i j) b.2 := by
  have hc (i j k) : AnalyticAt ℝ (christoffel g (inverse g) i j k) b.2 := by
    rw [christoffel_eq]
    exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ =>
      (A.inv i l).mul (((analyticAt_pd (A.metric l k) j).add
        (analyticAt_pd (A.metric l j) k)).sub (analyticAt_pd (A.metric j k) l)))
  exact (analyticAt_pd (analyticAt_pd A.k j) i).sub
    (Finset.analyticAt_fun_sum _ fun k _ => (hc k i j).mul (analyticAt_pd A.k k))

theorem Good.energy_an (A : Good g κ φ b) : AnalyticAt ℝ (energy κ (inverse g)) b.2 :=
  Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (A.inv i j).mul ((analyticAt_pd A.k i).mul (analyticAt_pd A.k j))

theorem Good.theta_an (A : Good g κ φ b) : Regular (theta g κ) b := by
  have hl : AnalyticAt ℝ (lap κ g (inverse g)) b.2 :=
    Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (A.inv i j).mul (A.hess_an i j)
  have ht : AnalyticAt ℝ (@Prod.fst ℝ Point) b := ContDiffAt.analyticAt (by fun_prop)
  have hx : AnalyticAt ℝ (@Prod.snd ℝ Point) b := ContDiffAt.analyticAt (by fun_prop)
  exact AnalyticAt.sub (AnalyticAt.mul (AnalyticAt.mul analyticAt_const A.data.scalar)
    (c_an A.k)) ((ht.mul (hl.comp hx)).add ((ht.pow 2).mul (A.energy_an.comp hx)))

theorem hess_phi {x : Point} (hk : AnalyticAt ℝ κ x) (g : Point → Eikonal.Mat)
    (i j : Fin 3) (t : ℝ) :
    pd i (confPhi (c κ t) j) x -
      ∑ k, christoffel g (inverse g) k i j x * confPhi (c κ t) k x =
      t * hessian κ g (inverse g) i j x := by
  have he : confPhi (c κ t) j =ᶠ[𝓝 x] fun y => t * pd j κ y :=
    hk.eventually_analyticAt.mono fun _ h => phi_scale h j t
  rw [pd_congr he, pd_const_mul (analyticAt_pd hk j).differentiableAt]
  simp only [phi_scale hk, hessian, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem trace_phi {x : Point} (hk : AnalyticAt ℝ κ x) (g : Point → Eikonal.Mat) (t : ℝ) :
    ∑ i, confPhi (c κ t) i x * (inverse g x *ᵥ fun k => confPhi (c κ t) k x) i =
      t ^ 2 * energy κ (inverse g) x := by
  simp only [energy, mulVec, dotProduct, phi_scale hk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Good.transformed (A : Good g κ φ b) (t : ℝ) (i j : Fin 3) :
    tfRicci (G g κ t) (I g κ t) i j b.2 =
      ricci g (inverse g) i j b.2 - t * hessian κ g (inverse g) j i b.2 +
        t ^ 2 * pd j κ b.2 * pd i κ b.2 + theta g κ t b.2 * g b.2 j i := by
  have hs : AnalyticAt ℝ (c κ t) b.2 := (c_an (b := (t, b.2)) A.k).slice
  have he : (∑ i, ∑ j, inverse g b.2 i j * (t * hessian κ g (inverse g) i j b.2)) =
      t * lap κ g (inverse g) b.2 := by
    simp only [lap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold tfRicci theta G I
  rw [A.invertible.ricci_conf hs.contDiffAt (c_ne _ _ _)]
  simp only [hess_phi A.k, trace_phi A.k, he]
  simp only [phi_scale A.k, confMetric, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_ofNat, symm_apply_of_transpose A.invertible.symm.self_of_nhds i j]
  ring

theorem confB_covector (g h : Eikonal.Mat) (f : Point) (i j : Fin 3) (t : ℝ) :
    ∑ k, confB g h (t • f) k i j * f k =
      2 * t * f i * f j - t * (∑ k, ∑ l, h k l * (f k * f l)) * g i j := by
  simp only [confB, Pi.smul_apply, smul_eq_mul, add_mul, sub_mul, ite_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mulVec, dotProduct]
  congr 1
  · ring
  · simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Good.hess_transformed (A : Good g κ φ b) (t : ℝ) (i j : Fin 3) :
    hessian κ (G g κ t) (I g κ t) i j b.2 =
      hessian κ g (inverse g) i j b.2 - 2 * t * pd i κ b.2 * pd j κ b.2 +
        t * energy κ (inverse g) b.2 * g b.2 i j := by
  have hs : AnalyticAt ℝ (c κ t) b.2 := (c_an (b := (t, b.2)) A.k).slice
  have hd := A.invertible.metricNear
  have ht : (fun i => confPhi (c κ t) i b.2) = t • fun i => pd i κ b.2 :=
    funext fun i => phi_scale A.k i t
  simp only [hessian, G, I, christoffel_conf hs.differentiableAt (c_ne _ _ _) hd.diff hd.inv_mul,
    add_mul, Finset.sum_add_distrib]
  rw [ht, confB_covector (f := fun i => pd i κ b.2)]
  unfold energy
  ring

def traceTerm (g : Point → Eikonal.Mat) (κ : Point → ℝ) (z : Phase) :=
  dt (fun y => theta g κ y.1.1 y.1.2) z + z.1.1 * energy κ (inverse g) z.1.2

def correctionR (g : Point → Eikonal.Mat) (κ : Point → ℝ) (z : Phase) :=
  weight κ z * traceTerm g κ z

theorem Good.correctionR_an (A : Good g κ φ z.1) : AnalyticAt ℝ (correctionR g κ) z :=
  A.w_an.mul ((dt_an A.theta_an.lift).add
    ((ContDiffAt.analyticAt (by fun_prop : ContDiffAt ℝ ⊤ (fun y : Phase => y.1.1) z)).mul
      (A.energy_an.comp (f := fun y : Phase => y.1.2) (ContDiffAt.analyticAt (by fun_prop)))))

theorem Good.deriv_curv (A : Good g κ φ z.1) (i j : Fin 3) :
    HasDerivAt (fun t => tfRicci (G g κ t) (I g κ t) i j z.1.2)
      (-hessian κ (G g κ z.1.1) (I g κ z.1.1) j i z.1.2 + traceTerm g κ z * g z.1.2 j i)
      z.1.1 := by
  have hd : HasDerivAt (fun t => theta g κ t z.1.2)
      (dt (fun y => theta g κ y.1.1 y.1.2) z) z.1.1 :=
    derivative_time A.theta_an.lift.differentiableAt
  simp_rw [A.transformed]
  have ht := hasDerivAt_id z.1.1
  have hh := (((hasDerivAt_const z.1.1 (ricci g (inverse g) i j z.1.2)).sub
    (ht.mul_const (hessian κ g (inverse g) j i z.1.2))).add
    (((ht.pow 2).mul_const (pd j κ z.1.2)).mul_const (pd i κ z.1.2))).add
    (hd.mul_const (g z.1.2 j i))
  rw [A.hess_transformed]
  convert hh using 1
  · rfl
  simp [traceTerm]
  ring

theorem Good.dt_rho (A : Good g κ φ z.1) :
    dt (rho g κ) z = -geo g κ (a κ) z + Q g κ z * correctionR g κ z := by
  have hd := derivative_time A.data.curvature_an.differentiableAt
  have he := hd.unique (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((A.deriv_curv i j).mul_const (z.2 i)).mul_const (z.2 j))
  unfold dt rho geo
  rw [he, D_a A, correctionR, mul_left_comm (Q g κ z), ← mul_assoc, weight_Q]
  rw [Finset.sum_comm]
  simp only [gqM, Finset.sum_mul, add_mul, neg_mul, Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end StationaryEnds.Hansen
