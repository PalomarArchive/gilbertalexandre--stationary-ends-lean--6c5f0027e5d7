module

public import StationaryEnds.MomentSymbol

/-!
# Variation of the geodesic derivative

Along the conformal path the parameter derivative of the geodesic
spray has a radial fiber term and a multiple of the metric polynomial.
The first gives the rank of the homogeneous symbol. The second is a trace.
-/

@[expose] public section

namespace StationaryEnds.Hansen

open Filter Topology Eikonal CoordinateHansen Full4D Matrix
open scoped ContDiff

noncomputable section

open Unrestricted

variable {g : Point → Eikonal.Mat} {Ω κ φ : Point → ℝ} {t : ℝ} {z : Phase} {b : Base}

def c (κ : Point → ℝ) (t : ℝ) := scale (fun x => t * κ x)
def G (g : Point → Eikonal.Mat) (κ : Point → ℝ) : Family := fun t => confMetric (c κ t) g
def I (g : Point → Eikonal.Mat) (κ : Point → ℝ) : Family :=
  fun t => confInv (c κ t) (inverse g)

def potential (φ κ : Point → ℝ) : Scalar := fun t x => Real.exp (-(t * κ x) / 2) * φ x

def u (κ : Point → ℝ) (z : Phase) : ℝ := κ z.1.2
def a (κ : Point → ℝ) (z : Phase) : ℝ := fderiv ℝ κ z.1.2 z.2
def r (g : Point → Eikonal.Mat) (κ : Point → ℝ) (z : Phase) : Point :=
  inverse g z.1.2 *ᵥ fun i => pd i κ z.1.2

def weight (κ : Point → ℝ) (z : Phase) : ℝ := (c κ z.1.1 z.1.2)⁻¹
def geo (g : Point → Eikonal.Mat) (κ : Point → ℝ) := D (G g κ) (I g κ)
def Q (g : Point → Eikonal.Mat) (κ : Point → ℝ) := normSq (G g κ)
def path (g : Point → Eikonal.Mat) (κ φ : Point → ℝ) := P (G g κ) (I g κ) (potential φ κ)

def rho (g : Point → Eikonal.Mat) (κ : Point → ℝ) := curvature (G g κ) (I g κ)

/-- Joint regularity around one parameter and base point. -/
structure Good (g : Point → Eikonal.Mat) (κ φ : Point → ℝ) (b : Base) : Prop where
  metric : ∀ i j, AnalyticAt ℝ (fun x => g x i j) b.2
  inv : ∀ i j, AnalyticAt ℝ (fun x => inverse g x i j) b.2
  invertible : MetricC3 g (inverse g) b.2
  k : AnalyticAt ℝ κ b.2
  f : AnalyticAt ℝ φ b.2

theorem good (C : Chart Ω g) (hk : AnalyticAt ℝ κ 0) (hf : AnalyticAt ℝ φ 0) (t : ℝ) :
    Good g κ φ (t, 0) := ⟨C.metric, C.inv_an, C.c3, hk, hf⟩

theorem c_ne (κ : Point → ℝ) (t : ℝ) (x : Point) : c κ t x ≠ 0 := (Real.exp_pos _).ne'

theorem c_an (hk : AnalyticAt ℝ κ b.2) : Regular (c κ) b := by
  have ht : AnalyticAt ℝ (fun y : Base => y.1) b := ContDiffAt.analyticAt (by fun_prop)
  have hx : AnalyticAt ℝ (fun y : Base => κ y.2) b :=
    hk.comp (f := Prod.snd) (ContDiffAt.analyticAt (by fun_prop))
  exact (analyticAt_const.mul (ht.mul hx)).rexp

namespace Good

theorem near (A : Good g κ φ b) : ∀ᶠ y in 𝓝 b, Good g κ φ y := by
  have ht := (continuousAt_snd.tendsto : Tendsto (@Prod.snd ℝ Point) (𝓝 b) (𝓝 b.2))
  filter_upwards [ht.eventually (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (A.metric i j).eventually_analyticAt), ht.eventually (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (A.inv i j).eventually_analyticAt),
    ht.eventually A.invertible.eventually, ht.eventually A.k.eventually_analyticAt,
    ht.eventually A.f.eventually_analyticAt] with x hm hi hi' hk hf
  exact ⟨hm, hi, hi', hk, hf⟩

theorem phase (A : Good g κ φ z.1) : ∀ᶠ y in 𝓝 z, Good g κ φ y.1 :=
  continuousAt_fst.tendsto.eventually A.near

theorem data (A : Good g κ φ b) : AnalyticMetric (G g κ) (I g κ) b := by
  have h := c_an A.k
  constructor
  · intro i j
    exact AnalyticAt.mul h ((A.metric i j).comp (f := Prod.snd)
      (ContDiffAt.analyticAt (by fun_prop)))
  · intro i j
    exact AnalyticAt.mul (AnalyticAt.inv h (c_ne _ _ _)) ((A.inv i j).comp (f := Prod.snd)
      (ContDiffAt.analyticAt (by fun_prop)))

theorem pot (A : Good g κ φ b) : Regular (potential φ κ) b := by
  have ht : AnalyticAt ℝ (fun y : Base => y.1) b := ContDiffAt.analyticAt (by fun_prop)
  have hx := A.k.comp (f := @Prod.snd ℝ Point) (ContDiffAt.analyticAt (by fun_prop))
  exact (((ht.mul hx).neg.div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).rexp).mul
    (A.f.comp (f := Prod.snd) (ContDiffAt.analyticAt (by fun_prop)))

theorem u_an (A : Good g κ φ z.1) : AnalyticAt ℝ (u κ) z :=
  A.k.comp (f := fun y : Phase => y.1.2) (ContDiffAt.analyticAt (by fun_prop))

theorem a_an (A : Good g κ φ z.1) : AnalyticAt ℝ (a κ) z :=
  ContDiffAt.analyticAt ((A.k.fderiv.comp (f := fun y : Phase => y.1.2)
    (ContDiffAt.analyticAt (by fun_prop))).contDiffAt.clm_apply (by fun_prop))

theorem r_an (A : Good g κ φ z.1) : AnalyticAt ℝ (r g κ) z := by
  refine ContDiffAt.analyticAt (contDiffAt_pi.mpr fun i => ?_)
  apply AnalyticAt.contDiffAt
  unfold r mulVec dotProduct
  apply sum_an
  intro j
  exact ((A.inv i j).mul (analyticAt_pd A.k j)).comp (f := fun y : Phase => y.1.2)
    (ContDiffAt.analyticAt (by fun_prop))

theorem w_an (A : Good g κ φ z.1) : AnalyticAt ℝ (weight κ) z :=
  (c_an A.k).lift.inv (c_ne _ _ _)

theorem path_an (A : Good g κ φ z.1) (n : ℕ) : AnalyticAt ℝ (path g κ φ n) z :=
  (A.data.moment A.pot n).symbol_an

theorem norm_zero (A : Good g κ φ z.1) : geo g κ (Q g κ) z = 0 := by
  refine D_normSq A.data ?_ ?_
  · simp [G, I, confMetric, confInv, 
      A.invertible.inv.self_of_nhds, smul_smul, c_ne]
  · simp [G, confMetric, Matrix.transpose_smul, A.invertible.symm.self_of_nhds]

end Good

theorem phi_scale {x : Point} (hk : AnalyticAt ℝ κ x) (i : Fin 3) (t : ℝ) :
    confPhi (c κ t) i x = t * pd i κ x := by
  have ha := hk.differentiableAt.const_mul t
  have hb := ha.const_mul 2
  have he : pd i (c κ t) x = c κ t x * pd i (fun y => 2 * (t * κ y)) x := by
    unfold c scale pd
    rw [fderiv_exp hb]
    rfl
  rw [confPhi, he, pd_const_mul ha, pd_const_mul hk.differentiableAt]
  have h := c_ne κ t x
  field_simp

theorem confB_vector (g h : Eikonal.Mat) (f v : Point) (k : Fin 3) :
    ∑ i, ∑ j, confB g h f k i j * v i * v j =
      2 * (∑ i, v i * f i) * v k - gqM g v * (h *ᵥ f) k := by
  simp only [confB, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [gqM, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def correction (g : Point → Eikonal.Mat) (κ : Point → ℝ) (z : Phase) : Point :=
  (2 * a κ z) • z.2 - gqM (g z.1.2) z.2 • r g κ z

theorem Good.connection (A : Good g κ φ z.1) (t : ℝ) :
    chrV (G g κ t) (I g κ t) z.1.2 z.2 =
      chrV g (inverse g) z.1.2 z.2 + t • correction g κ z := by
  have hs : AnalyticAt ℝ (c κ t) z.1.2 := (c_an (b := (t, z.1.2)) A.k).slice
  have hd := A.invertible.metricNear
  ext k
  simp only [chrV, G, I, christoffel_conf hs.differentiableAt (c_ne _ _ _) hd.diff hd.inv_mul,
    add_mul, Finset.sum_add_distrib, confB_vector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ht : (fun i => confPhi (c κ t) i z.1.2) = t • fun i => pd i κ z.1.2 :=
    funext fun i => phi_scale A.k i t
  rw [ht, Matrix.mulVec_smul]
  simp only [correction, a, fderiv_apply_eq_sum_pd, r, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  simp only [phi_scale A.k, mul_left_comm (z.2 _) t, ← Finset.mul_sum]
  ring

theorem Good.d_spray (A : Good g κ φ z.1) :
    fderiv ℝ (spray (G g κ) (I g κ)) z ((1, 0), 0) = ((0, 0), -correction g κ z) := by
  have hd := derivative_time A.data.spray_an.differentiableAt
  simp only [spray, A.connection] at hd
  have he : HasDerivAt (fun t : ℝ => -(chrV g (inverse g) z.1.2 z.2 + t • correction g κ z))
      (-correction g κ z) z.1.1 := by
    have hx := (((hasDerivAt_id z.1.1).smul_const (correction g κ z)).const_add
      (chrV g (inverse g) z.1.2 z.2)).neg
    rw [one_smul] at hx
    exact hx
  exact hd.unique ((hasDerivAt_const _ ((0 : ℝ), z.2)).prodMk he)

theorem weight_Q (g : Point → Eikonal.Mat) (κ : Point → ℝ) (z : Phase) :
    weight κ z * Q g κ z = gqM (g z.1.2) z.2 := by
  unfold Q normSq G confMetric weight gqM
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  have hc := c_ne κ z.1.1 z.1.2
  field_simp

def vertical (g : Point → Eikonal.Mat) (κ : Point → ℝ) (H : Phase → ℝ) (z : Phase) : ℝ :=
  weight κ z * fderiv ℝ H z ((0, 0), r g κ z)

theorem Good.vertical_an (A : Good g κ φ z.1) {H : Phase → ℝ} (hh : AnalyticAt ℝ H z) :
    AnalyticAt ℝ (vertical g κ H) z :=
  A.w_an.mul (deriv_an hh (analyticAt_const.prod A.r_an))

theorem Good.commute (A : Good g κ φ z.1) {H : Phase → ℝ} (hh : AnalyticAt ℝ H z) :
    dt (geo g κ H) z = geo g κ (dt H) z -
      2 * a κ z * fderiv ℝ H z ((0, 0), z.2) + Q g κ z * vertical g κ H z := by
  have hs := (hh.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  have he : ((0, 0), -correction g κ z) =
      gqM (g z.1.2) z.2 • (((0, 0), r g κ z) : Phase) -
        (2 * a κ z) • (((0, 0), z.2) : Phase) := by
    simp [correction, Prod.smul_mk, Prod.mk_sub_mk]
  unfold dt geo D
  rw [fderiv_clm_apply hh.fderiv.differentiableAt A.data.spray_an.differentiableAt,
    fderiv_clm_apply hh.fderiv.differentiableAt (differentiableAt_const _)]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply, zero_apply,
    map_zero, zero_add, A.d_spray, he, map_sub, map_smul, smul_eq_mul]
  rw [hs.eq ((1, 0), 0), ← weight_Q g κ z, vertical]
  ring

theorem Good.geo_u (A : Good g κ φ z.1) : geo g κ (u κ) z = a κ z := by
  have hd := A.u_an.differentiableAt
  have hv := (tangent_v hd (chrV (G g κ z.1.1) (I g κ z.1.1) z.1.2 z.2)).unique
    (hasDerivAt_const _ (κ z.1.2))
  rw [geo, spray_split hd, hv, sub_zero, a, fderiv_apply_eq_sum_pd]
  rfl

end

end StationaryEnds.Hansen
