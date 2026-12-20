module

public import StationaryEnds.FourDRicci

/-!
# Coordinate prolongation of the Killing equation

Differentiating the Killing equation and combining three permutations of
its indices gives the second derivative of a Killing field. The argument
uses the lower Christoffel symbols and applies in arbitrary dimension and
signature.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Matrix

variable {n : ℕ}

/-- The coordinate Killing equation at one point. -/
def KillingAt (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i j, (∑ k, (Y x k * pd k (fun y => g y i j) x + g x k j * pd i (fun y => Y y k) x +
    g x i k * pd j (fun y => Y y k) x)) = 0

section Prolongation

variable {g h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {Y : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}

private noncomputable def lowerChr (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (k i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  1/2 * (pd i (fun y => g y k j) x + pd j (fun y => g y k i) x - pd k (fun y => g y i j) x)

private theorem lowerChr_eq (G : MetricC3 g h x) (k i j : Fin n) :
    lowerChr g k i j x = ∑ l, christoffel g h l i j x * g x l k :=
  (chrAt_lower (dg := fun a => dMat g a x) G.metricNear.inv_symm G.metricNear.inv_mul i j k).symm

private theorem pd_lowerChr_eq (G : MetricC3 g h x) (a k i j : Fin n) :
    pd a (lowerChr g k i j) x =
      ∑ l, (pd a (christoffel g h l i j) x * g x l k +
        christoffel g h l i j x * pd a (fun y => g y l k) x) := by
  have hev : lowerChr g k i j =ᶠ[𝓝 x] fun y => ∑ l, christoffel g h l i j y * g y l k :=
    G.eventually.mono fun _ hG => lowerChr_eq hG k i j
  rw [pd_congr hev, pd_sum _ fun l _ =>
    (G.diff_christoffel l i j).fun_mul (G.metricNear.diff l k)]
  exact Finset.sum_congr rfl fun l _ => pd_mul (G.diff_christoffel l i j) (G.metricNear.diff l k) a

private theorem pd_lowerChr (G : MetricC3 g h x) (a k i j : Fin n) :
    pd a (lowerChr g k i j) x =
    1/2 * (pd a (pd i (fun y => g y k j)) x + pd a (pd j (fun y => g y k i)) x -
      pd a (pd k (fun y => g y i j)) x) := by
  have d (l s t : Fin n) := (G.contDiffAt_pdg l s t).differentiableAt (by norm_num)
  unfold lowerChr
  rw [pd_const_mul (((d i k j).fun_add (d j k i)).fun_sub (d k i j)),
    pd_sub ((d i k j).fun_add (d j k i)) (d k i j), pd_add (d i k j) (d j k i)]

private noncomputable def dKillingTerm (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (a i j l : Fin n) : ℝ :=
  pd a (fun y => Y y l) x * pd l (fun y => g y i j) x +
  Y x l * pd a (pd l (fun y => g y i j)) x +
  (pd a (fun y => g y l j) x * pd i (fun y => Y y l) x +
    g x l j * pd a (pd i (fun y => Y y l)) x) +
  (pd a (fun y => g y i l) x * pd j (fun y => Y y l) x +
    g x i l * pd a (pd j (fun y => Y y l)) x)

private theorem dKilling_zero (G : MetricC3 g h x) (hY : ContDiffAt ℝ 2 Y x)
    (hK : ∀ᶠ y in 𝓝 x, KillingAt g Y y) (a i j : Fin n) :
    ∑ l, dKillingTerm g Y x a i j l = 0 := by
  have hYc := contDiffAt_pi.mp hY
  have hYd (l : Fin n) := (hYc l).differentiableAt (by norm_num)
  have hdY (m l : Fin n) := differentiableAt_pd_of_c2 (hYc l) m
  have hdg (l : Fin n) := (G.contDiffAt_pdg l i j).differentiableAt (by norm_num)
  have hd₁ (l : Fin n) := (hYd l).fun_mul (hdg l)
  have hd₂ (l : Fin n) := (G.metricNear.diff l j).fun_mul (hdY i l)
  have hd₃ (l : Fin n) := (G.metricNear.diff i l).fun_mul (hdY j l)
  have hev : (fun z => ∑ l, (Y z l * pd l (fun y => g y i j) z +
      g z l j * pd i (fun y => Y y l) z + g z i l * pd j (fun y => Y y l) z)) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ) := hK.mono fun _ hz => hz i j
  have e := pd_eventually_const hev a
  rw [pd_sum _ fun l _ => ((hd₁ l).fun_add (hd₂ l)).fun_add (hd₃ l)] at e
  rw [← e]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_add ((hd₁ l).fun_add (hd₂ l)) (hd₃ l), pd_add (hd₁ l) (hd₂ l),
    pd_mul (hYd l) (hdg l), pd_mul (G.metricNear.diff l j) (hdY i l),
    pd_mul (G.metricNear.diff i l) (hdY j l)]
  rfl

private theorem dKilling_cycle (G : MetricC3 g h x) (hY : ContDiffAt ℝ 2 Y x) (i j k l : Fin n) :
    1/2 * (dKillingTerm g Y x i k j l + dKillingTerm g Y x j k i l -
      dKillingTerm g Y x k i j l) =
    g x l k * pd i (pd j (fun y => Y y l)) x +
      lowerChr g k l j x * pd i (fun y => Y y l) x +
      lowerChr g k i l x * pd j (fun y => Y y l) x +
      lowerChr g l i j x * pd k (fun y => Y y l) x +
      Y x l * pd l (lowerChr g k i j) x := by
  have hYl := contDiffAt_pi.mp hY l
  have hgc (s t : Fin n) : ContDiffAt ℝ 2 (fun z => g z s t) x := (G.smooth s t).of_le (by norm_num)
  have hs := symm_apply_of_transpose G.symm.self_of_nhds
  rw [pd_lowerChr G]
  simp only [dKillingTerm, lowerChr]
  rw [pd_comm (hgc k j) i l, pd_comm (hgc k i) j l, pd_comm (hgc i j) k l,
    pd_comm hYl k i, pd_comm hYl k j, pd_comm hYl j i, hs k l, hs i l]
  ring

private theorem killing_lowered (G : MetricC3 g h x) (hY : ContDiffAt ℝ 2 Y x)
    (hK : ∀ᶠ y in 𝓝 x, KillingAt g Y y) (i j k : Fin n) :
    ∑ l, (g x l k * pd i (pd j (fun y => Y y l)) x +
      lowerChr g k l j x * pd i (fun y => Y y l) x +
      lowerChr g k i l x * pd j (fun y => Y y l) x +
      lowerChr g l i j x * pd k (fun y => Y y l) x +
      Y x l * pd l (lowerChr g k i j) x) = 0 := by
  simp_rw [← dKilling_cycle G hY]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    dKilling_zero G hY hK, dKilling_zero G hY hK, dKilling_zero G hY hK]
  ring

/-- The affine connection equation for an infinitesimal isometry.
It holds in every signature, in the coordinate frame itself. -/
theorem killing_hessian (G : MetricC3 g h x) (hY : ContDiffAt ℝ 2 Y x)
    (hK : ∀ᶠ y in 𝓝 x, KillingAt g Y y) (i j k : Fin n) :
    pd i (pd j (fun y => Y y k)) x = ∑ l,
      (christoffel g h l i j x * pd l (fun y => Y y k) x -
        christoffel g h k l j x * pd i (fun y => Y y l) x -
        christoffel g h k i l x * pd j (fun y => Y y l) x -
        Y x l * pd l (christoffel g h k i j) x) := by
  let T (s : Fin n) := pd i (pd j (fun y => Y y s)) x
  let A (s l : Fin n) := christoffel g h l i j x * pd l (fun y => Y y s) x -
    christoffel g h s l j x * pd i (fun y => Y y l) x -
    christoffel g h s i l x * pd j (fun y => Y y l) x -
    Y x l * pd l (christoffel g h s i j) x
  have hlower (a : Fin n) : ∑ s, g x s a * (T s - ∑ l, A s l) = 0 := by
    have e := killing_lowered G hY hK i j a
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]
    let K (r l : Fin n) := Y x l * pd l (fun y => g y r a) x +
      g x l a * pd r (fun y => Y y l) x + g x r l * pd a (fun y => Y y l) x
    have hzero : ∑ r, christoffel g h r i j x * ∑ l, K r l = 0 := by
      have he (r : Fin n) : ∑ l, K r l = 0 := hK.self_of_nhds r a
      simp only [he, mul_zero, Finset.sum_const_zero]
    let D (r l : Fin n) := christoffel g h r i j x * g x l a * pd r (fun y => Y y l) x
    have hzero' : ∑ r, ∑ l, (christoffel g h r i j x * K r l - D r l + D l r) = 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hzero, Finset.sum_comm (f := D)]
      ring
    let L (l : Fin n) := lowerChr g a l j x * pd i (fun y => Y y l) x +
      lowerChr g a i l x * pd j (fun y => Y y l) x +
      lowerChr g l i j x * pd a (fun y => Y y l) x + Y x l * pd l (lowerChr g a i j) x
    have he : (∑ l, g x l a * T l) + ∑ l, L l = 0 := by
      rw [← Finset.sum_add_distrib, ← e]
      exact Finset.sum_congr rfl fun l _ => by simp only [T, L]; ring
    have hcorr : ∑ l, L l = -(∑ s, g x s a * ∑ l, A s l) := by
      rw [← zero_add (-(∑ s, g x s a * ∑ l, A s l)), ← hzero', ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun s l =>
        christoffel g h s i j x * K s l - D s l + D l s + -(g x s a * A s l))]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [L, lowerChr_eq G, pd_lowerChr_eq G, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by simp only [A, K, D]; ring
    rw [hcorr] at he
    exact he
  have hm : g x *ᵥ (fun s => T s - ∑ l, A s l) = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct]
    rw [Pi.zero_apply, ← hlower a]
    exact Finset.sum_congr rfl fun s _ => by rw [symm_apply_of_transpose G.symm.self_of_nhds a s]
  have e := congrArg (fun z => h x *ᵥ z) hm
  rw [Matrix.mulVec_mulVec, G.metricNear.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at e
  exact sub_eq_zero.mp (congrFun e k)

theorem pd_vec_component (hY : DifferentiableAt ℝ Y x) (a k : Fin n) :
    pd a Y x k = pd a (fun y => Y y k) x := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
  have e : HasFDerivAt (fun y => Y y k) (p.comp (fderiv ℝ Y x)) x :=
    p.hasFDerivAt.comp x hY.hasFDerivAt
  rw [pd_of_hasFDerivAt e]
  rfl

/-- Differentiation in a symmetry direction of the coordinates preserves the
Killing equation. In particular `∂ₜY` is Killing for a stationary metric. -/
theorem killing_pd (G : MetricC3 g h x) (hY : ContDiffAt ℝ 2 Y x)
    (hK : ∀ᶠ y in 𝓝 x, KillingAt g Y y) (a : Fin n)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i j, pd a (fun z => g z i j) y = 0) :
    KillingAt g (pd a Y) x := by
  have he (k : Fin n) : (fun z => pd a Y z k) =ᶠ[𝓝 x] pd a (fun z => Y z k) :=
    (hY.eventually (by simp)).mono fun _ hz => pd_vec_component (hz.differentiableAt (by norm_num)) a k
  have hg (k i j : Fin n) : pd a (pd k (fun z => g z i j)) x = 0 := by
    rw [pd_comm ((G.smooth i j).of_le (by norm_num)) a k]
    exact pd_eventually_const (ha.mono fun _ hy => hy i j) k
  intro i j
  rw [← dKilling_zero G hY hK a i j]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hyk := contDiffAt_pi.mp hY k
  rw [pd_congr (he k) i, pd_congr (he k) j, pd_comm hyk i a, pd_comm hyk j a,
    pd_vec_component (hY.differentiableAt (by norm_num)) a k]
  simp only [dKillingTerm, hg, ha.self_of_nhds, mul_zero, zero_mul, zero_add, add_zero]

end Prolongation

/-- Time differentiation commutes with the Killing equation for a stationary
metric written in norm, shift and orbit variables. -/
theorem killing_time_stat4 {V : (Fin 3 → ℝ) → ℝ} {α : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {p : Fin 4 → ℝ}
    {Y : (Fin 4 → ℝ) → Fin 4 → ℝ} (hV : ContDiffAt ℝ 3 V (spat p)) (hV0 : V (spat p) ≠ 0)
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p)) (hγ : MetricC3 γ γi (spat p))
    (hY : ContDiffAt ℝ 2 Y p) (hK : ∀ᶠ q in 𝓝 p, KillingAt (stat4 V α γ) Y q) :
    KillingAt (stat4 V α γ) (pd 0 Y) p := by
  refine killing_pd (metricC3_stat4 hV hV0 hα hγ) hY hK 0 ?_
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  have hg := contDiffAt_stationaryMetric4D_entry hV hV0 hα hγ.smooth i j
  filter_upwards [eventually_spat (hg.eventually (by simp))] with q hq
  exact pd_spat_zero (f := fun z => stationaryMetric4D (V z) (α z) (γ z) i j)
    (hq.differentiableAt (by norm_num))

end StationaryEnds
