module

public import StationaryEnds.StationaryKilling

/-!
# Infinitesimal invariance of the observer scalars

The Killing Hessian identity implies invariance of the (1,3) curvature
tensor. Kronecker products then turn the squared norms of the curvature
and of the shift curl into positive quadratic forms, with their own
Killing equations for the induced actions on the tensor components.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Matrix ADM

section Tensor

variable {n : ℕ}

set_option maxHeartbeats 700000 in
private theorem curvature_action
    (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (d₂Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (Y : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (J : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j a, H i a j = H j a i) (hJ : ∀ i j, J i j = J j i)
    (h₁ : ∀ i, (∑ a, Y a • dconnMat dΓ a i) = C * connMat Γ i - connMat Γ i * C -
      (∑ a, C a i • connMat Γ a) - H i)
    (h₂ : ∀ i j, (∑ a, Y a • dconnMat (d₂Γ a) i j) =
      H i * connMat Γ j + C * dconnMat dΓ i j - dconnMat dΓ i j * C - connMat Γ j * H i -
      (∑ a, H i a j • connMat Γ a) - (∑ a, C a j • dconnMat dΓ i a) -
      J i j - (∑ a, C a i • dconnMat dΓ a j))
    (i j : Fin n) :
    (∑ a, Y a • dcurvMat Γ dΓ d₂Γ a i j) =
      C * curvMat Γ dΓ i j - curvMat Γ dΓ i j * C -
      (∑ a, C a i • curvMat Γ dΓ a j) - (∑ a, C a j • curvMat Γ dΓ i a) := by
  simp only [dcurvMat, curvMat, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have e₁ (c : Fin n → ℝ) (F : Fin n → Matrix (Fin n) (Fin n) ℝ)
      (M : Matrix (Fin n) (Fin n) ℝ) :
      (∑ a, c a • (F a * M)) = (∑ a, c a • F a) * M := by
    simp only [Finset.sum_mul, smul_mul_assoc]
  have e₂ (c : Fin n → ℝ) (F : Fin n → Matrix (Fin n) (Fin n) ℝ)
      (M : Matrix (Fin n) (Fin n) ℝ) :
      (∑ a, c a • (M * F a)) = M * (∑ a, c a • F a) := by
    simp only [Finset.mul_sum, mul_smul_comm]
  simp only [e₁, e₂]
  rw [h₂ i j, h₂ j i, hJ j i]
  simp only [hH j i, h₁]
  noncomm_ring

variable {g h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {Y : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}

private theorem d_killing_hessian (G : MetricC3 g h x) (hY : ContDiffAt ℝ 3 Y x)
    (hK : ∀ᶠ y in 𝓝 x, KillingAt g Y y) (a i j k : Fin n) :
    pd a (pd i (pd j (fun y => Y y k))) x =
      ∑ l, (pd a (christoffel g h l i j) x * pd l (fun y => Y y k) x +
        christoffel g h l i j x * pd a (pd l (fun y => Y y k)) x -
        (pd a (christoffel g h k l j) x * pd i (fun y => Y y l) x +
          christoffel g h k l j x * pd a (pd i (fun y => Y y l)) x) -
        (pd a (christoffel g h k i l) x * pd j (fun y => Y y l) x +
          christoffel g h k i l x * pd a (pd j (fun y => Y y l)) x) -
        (pd a (fun y => Y y l) x * pd l (christoffel g h k i j) x +
          Y x l * pd l (pd a (christoffel g h k i j)) x)) := by
  have hd : pd i (pd j (fun y => Y y k)) =ᶠ[𝓝 x] fun z =>
      ∑ l, (christoffel g h l i j z * pd l (fun y => Y y k) z -
        christoffel g h k l j z * pd i (fun y => Y y l) z -
        christoffel g h k i l z * pd j (fun y => Y y l) z -
        Y z l * pd l (christoffel g h k i j) z) := by
    filter_upwards [G.eventually, hY.eventually (by simp), hK.eventually_nhds] with z hg hy hk
    exact killing_hessian hg (hy.of_le (by norm_num)) hk i j k
  have hYd := contDiffAt_pi.mp hY
  have d₁ (l : Fin n) := (hYd l).differentiableAt (by norm_num)
  have d₂ (r l : Fin n) := differentiableAt_pd_of_c2 ((hYd l).of_le (by norm_num)) r
  have dA (l : Fin n) := (G.diff_christoffel l i j).fun_mul (d₂ l k)
  have dB (l : Fin n) := (G.diff_christoffel k l j).fun_mul (d₂ i l)
  have dC (l : Fin n) := (G.diff_christoffel k i l).fun_mul (d₂ j l)
  have dD (l : Fin n) := (d₁ l).fun_mul (G.diff_pd_christoffel l k i j)
  rw [pd_congr hd a, pd_sum _ fun l _ =>
    (((dA l).fun_sub (dB l)).fun_sub (dC l)).fun_sub (dD l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_sub (((dA l).fun_sub (dB l)).fun_sub (dC l)) (dD l),
    pd_sub ((dA l).fun_sub (dB l)) (dC l), pd_sub (dA l) (dB l),
    pd_mul (G.diff_christoffel l i j) (d₂ l k), pd_mul (G.diff_christoffel k l j) (d₂ i l),
    pd_mul (G.diff_christoffel k i l) (d₂ j l), pd_mul (d₁ l) (G.diff_pd_christoffel l k i j),
    pd_comm (G.contDiffAt_christoffel k i j) a l]

set_option maxHeartbeats 700000 in
/-- The curvature tensor is invariant under the infinitesimal isometry.
The right side is the induced action of the derivative of `Y` on one
contravariant and three covariant indices. -/
theorem killing_riemann (G : MetricC3 g h x) (hY : ContDiffAt ℝ 3 Y x)
    (hK : ∀ᶠ y in 𝓝 x, KillingAt g Y y) (k l i j : Fin n) :
    fderiv ℝ (riemann g h k l i j) x (Y x) =
      (∑ a, jacMat Y x k a * riemann g h a l i j x) -
      (∑ a, jacMat Y x a l * riemann g h k a i j x) -
      (∑ a, jacMat Y x a i * riemann g h k l a j x) -
      (∑ a, jacMat Y x a j * riemann g h k l i a x) := by
  let H (a : Fin n) := Matrix.of fun k l => pd a (pd l (fun y => Y y k)) x
  let J (a b : Fin n) := Matrix.of fun k l => pd a (pd b (pd l (fun y => Y y k))) x
  have hYc := contDiffAt_pi.mp hY
  have hH (a b r : Fin n) : H a r b = H b r a :=
    pd_comm ((hYc r).of_le (by norm_num)) a b
  have hJ (a b : Fin n) : J a b = J b a := by
    ext c d
    exact pd_comm (contDiffAt_pd (hYc c) (by norm_num) d) a b
  suffices hcurv :
      (∑ a, Y x a • dcurvMat (chrArr g h x) (dchrArr g h x) (d2chrArr g h x) a i j) =
        jacMat Y x * curvMat (chrArr g h x) (dchrArr g h x) i j -
        curvMat (chrArr g h x) (dchrArr g h x) i j * jacMat Y x -
        (∑ a, jacMat Y x a i • curvMat (chrArr g h x) (dchrArr g h x) a j) -
        (∑ a, jacMat Y x a j • curvMat (chrArr g h x) (dchrArr g h x) i a) by
    rw [direction_eq_sum_pd]
    have e := congrFun (congrFun hcurv k) l
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply,
      ← driemAt_eq_dcurvMat, ← riemAt_eq_curvMat, mul_comm] at e
    simp only [G.pd_riemann, riemann_eq_riemAt]
    exact e
  refine curvature_action _ _ _ _ _ H J hH hJ ?_ ?_ i j
  · intro p
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply,
      H, jacMat, connMat, dconnMat, Matrix.of_apply, chrArr, dchrArr,
      killing_hessian G (hY.of_le (by norm_num)) hK, Finset.sum_sub_distrib, mul_comm]
    ring
  · intro p q
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, J, H, jacMat, connMat, dconnMat, Matrix.of_apply, chrArr, dchrArr, d2chrArr,
      d_killing_hessian G hY hK, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_comm]
    ring

end Tensor

section Contractions

open scoped Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : Coord → Matrix ι ι ℝ} {N : Coord → Matrix κ κ ℝ}
  {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} {x v : Coord}

private structure Preserved (M : Coord → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (x v : Coord) : Prop where
  diff : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x
  lie : ∀ i j, fderiv ℝ (fun y => M y i j) x v = -(Aᵀ * M x + M x * A) i j

private noncomputable def tensorAction [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) : Matrix (ι × κ) (ι × κ) ℝ :=
  A ⊗ₖ (1 : Matrix κ κ ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ B

private theorem tensorAction_apply [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (u : ι × κ → ℝ) (i : ι) (k : κ) :
    (tensorAction A B *ᵥ u) (i,k) =
      (∑ j, A i j * u (j,k)) + ∑ l, B k l * u (i,l) := by
  rw [tensorAction, Matrix.add_mulVec, Pi.add_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, zero_mul, one_mul, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun j l => if i = j then B k l * u (j,l) else 0)]
  simp

private theorem Preserved.tensor [DecidableEq ι] [DecidableEq κ]
    (hM : Preserved M A x v) (hN : Preserved N B x v) :
    Preserved (fun y => M y ⊗ₖ N y) (tensorAction A B) x v := by
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩
    exact (hM.diff i j).fun_mul (hN.diff k l)
  · rintro ⟨i,k⟩ ⟨j,l⟩
    simp only [tensorAction, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose,
      Matrix.transpose_one, add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.add_apply, Matrix.kronecker_apply]
    rw [fderiv_fun_mul (hM.diff i j) (hN.diff k l), _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, hM.lie, hN.lie]
    simp only [Matrix.add_apply, smul_eq_mul]
    ring

private theorem preserved_metric {q : Coefficients} {b : Coord → Coord}
    (G : MetricC3 q (fun z => (q z)⁻¹) x) (hK : KillingAt q b x) :
    Preserved q (jacMat b x) x (b x) := by
  refine ⟨G.metricNear.diff, ?_⟩
  intro i j
  rw [direction_eq_sum_pd]
  have e := hK i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, jacMat,
    Matrix.of_apply, Finset.sum_add_distrib, mul_comm] at e ⊢
  linear_combination e

private theorem preserved_inverse {q : Coefficients} {b : Coord → Coord}
    (G : MetricC3 q (fun z => (q z)⁻¹) x) (hK : KillingAt q b x) :
    Preserved (fun z => (q z)⁻¹) (-(jacMat b x)ᵀ) x (b x) := by
  have hm := preserved_metric G hK
  have hsum : (∑ a, b x a • dMat q a x) = -(jacMat b x)ᵀ * q x - q x * jacMat b x := by
    ext i j
    rw [neg_mul, sub_eq_add_neg, ← neg_add, Matrix.neg_apply, ← hm.lie, direction_eq_sum_pd]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dMat, Matrix.of_apply]
  have hgi : (q x)⁻¹ * q x = 1 := G.metricNear.inv_mul
  have hSi : q x * (q x)⁻¹ = 1 := G.inv.self_of_nhds
  have hinv : (∑ a, b x a • dMat (fun z => (q z)⁻¹) a x) =
      -((-(jacMat b x)ᵀ)ᵀ * (q x)⁻¹ + (q x)⁻¹ * (-(jacMat b x)ᵀ)) := by
    calc
      _ = -((q x)⁻¹ * (∑ a, b x a • dMat q a x) * (q x)⁻¹) := by
        simp only [G.metricNear.dMat_inv, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
          smul_mul_assoc, smul_neg, Finset.sum_neg_distrib]
      _ = _ := by
        rw [hsum]
        simp only [Matrix.transpose_neg, Matrix.transpose_transpose, neg_mul, mul_neg,
          mul_sub, sub_mul, Matrix.mul_assoc, hSi, Matrix.mul_one]
        rw [← Matrix.mul_assoc (q x)⁻¹ (q x), hgi, Matrix.one_mul]
        abel
  refine ⟨G.metricNear.diffInv, ?_⟩
  intro i j
  rw [direction_eq_sum_pd]
  have e := congrFun (congrFun hinv i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dMat, Matrix.of_apply,
    Matrix.neg_apply] at e
  exact e

private theorem Preserved.quadratic {u : Coord → ι → ℝ}
    (hM : Preserved M A x v)
    (hu : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (hX : ∀ i, fderiv ℝ (fun y => u y i) x v = (A *ᵥ u x) i) :
    fderiv ℝ (fun y => u y ⬝ᵥ M y *ᵥ u y) x v = 0 := by
  have h₁ (i j : ι) := (hM.diff i j).fun_mul (hu j)
  have h₂ (i : ι) := DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => h₁ i j
  have e : fderiv ℝ (fun y => u y ⬝ᵥ M y *ᵥ u y) x v =
      (A *ᵥ u x) ⬝ᵥ M x *ᵥ u x + u x ⬝ᵥ M x *ᵥ (A *ᵥ u x) -
      u x ⬝ᵥ (Aᵀ * M x + M x * A) *ᵥ u x := by
    simp only [dotProduct, Matrix.mulVec]
    rw [fderiv_fun_sum (fun i _ => (hu i).fun_mul (h₂ i)),
      _root_.sum_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul (hu i) (h₂ i), _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, hX, fderiv_fun_sum (fun j _ => h₁ i j), _root_.sum_apply]
    have h3 (j : ι) :
        fderiv ℝ (fun y => M y i j * u y j) x v =
          M x i j * (A *ᵥ u x) j - (Aᵀ * M x + M x * A) i j * u x j := by
      rw [fderiv_fun_mul (hM.diff i j) (hu j), _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, hX, hM.lie, smul_eq_mul, smul_eq_mul]
      ring
    simp only [h3, smul_eq_mul, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
    ring
  rw [e, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (u x) Aᵀ, Matrix.vecMul_transpose]
  ring

private theorem quad_zero {u : ι → ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    u ⬝ᵥ M *ᵥ u = 0 ↔ u = 0 := by
  constructor
  · intro he
    by_contra hn
    have e := hM.dotProduct_mulVec_pos hn
    simp only [star_trivial, he, lt_self_iff_false] at e
  · rintro rfl
    simp

private noncomputable def curlVector (α : Coord → Coord) (x : Coord) (p : Fin 3 × Fin 3) :=
  shiftCurl α x p.1 p.2

private noncomputable def riemannVector (q : Coefficients) (x : Coord)
    (p : Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  riemann q (fun z => (q z)⁻¹) p.1 p.2.1 p.2.2.1 p.2.2.2 x

private theorem curl_norm (q : Coefficients) (α : Coord → Coord) :
    shiftCurlSq q α = fun y =>
      (1/2) * (curlVector α y ⬝ᵥ ((q y)⁻¹ ⊗ₖ (q y)⁻¹) *ᵥ curlVector α y) := by
  funext y
  simp only [shiftCurlSq, curlVector, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem riemann_norm (q : Coefficients) :
    restCurvatureSq q = fun y =>
      riemannVector q y ⬝ᵥ (q y ⊗ₖ ((q y)⁻¹ ⊗ₖ ((q y)⁻¹ ⊗ₖ (q y)⁻¹))) *ᵥ riemannVector q y := by
  funext y
  simp only [restCurvatureSq, riemannVector, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

variable {q : Coefficients} {α b : Coord → Coord}

/-- The observer norm detects precisely the vanishing of the shift curvature. -/
theorem shiftCurlSq_zero_iff (hq : (q x).PosDef) :
    shiftCurlSq q α x = 0 ↔ ∀ i j, pd i (fun z => α z j) x = pd j (fun z => α z i) x := by
  rw [curl_norm, mul_eq_zero, or_iff_right (by norm_num : (1/2 : ℝ) ≠ 0),
    quad_zero (hq.inv.kronecker hq.inv)]
  constructor
  · intro h i j
    exact sub_eq_zero.mp (congrFun h (i,j))
  · intro h
    funext p
    exact sub_eq_zero.mpr (h p.1 p.2)

/-- The squared curvature of a positive definite observer metric vanishes
exactly when every component of its Riemann tensor vanishes. -/
theorem restCurvatureSq_zero_iff (hq : (q x).PosDef) :
    restCurvatureSq q x = 0 ↔ ∀ k l i j, riemann q (fun z => (q z)⁻¹) k l i j x = 0 := by
  rw [riemann_norm, quad_zero (hq.kronecker (hq.inv.kronecker (hq.inv.kronecker hq.inv)))]
  constructor
  · intro h k l i j
    exact congrFun h (k,l,i,j)
  · intro h
    funext p
    exact h p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem tensorAction_apply_right [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (u : ι × κ → ℝ) (i : ι) (k : κ) :
    (tensorAction A B *ᵥ u) (i,k) =
      (∑ j, A i j * u (j,k)) + (B *ᵥ fun l => u (i,l)) k :=
  tensorAction_apply A B u i k

/-- Infinitesimal preservation of the observer's shift-curvature invariant. -/
theorem killing_shiftCurlSq (G : MetricC3 q (fun z => (q z)⁻¹) x)
    (hα : ContDiffAt ℝ 2 α x) (hK : KillingAt q b x) (hc : PreservesCurlAt α b x) :
    fderiv ℝ (shiftCurlSq q α) x (b x) = 0 := by
  have hI := preserved_inverse G hK
  have hu (p : Fin 3 × Fin 3) : DifferentiableAt ℝ (fun y => curlVector α y p) x :=
    (differentiableAt_pd_of_c2 (contDiffAt_pi.mp hα p.2) p.1).fun_sub
      (differentiableAt_pd_of_c2 (contDiffAt_pi.mp hα p.1) p.2)
  have hX (p : Fin 3 × Fin 3) :
      fderiv ℝ (fun y => curlVector α y p) x (b x) =
        (tensorAction (-(jacMat b x)ᵀ) (-(jacMat b x)ᵀ) *ᵥ curlVector α x) p := by
    obtain ⟨i,j⟩ := p
    rw [tensorAction_apply, direction_eq_sum_pd]
    have e := hc i j
    simp only [curlVector, jacMat, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply,
      neg_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib] at e ⊢
    simp only [mul_comm] at e ⊢
    linear_combination e
  rw [curl_norm]
  have hd : DifferentiableAt ℝ
      (fun y => curlVector α y ⬝ᵥ ((q y)⁻¹ ⊗ₖ (q y)⁻¹) *ᵥ curlVector α y) x :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun i _ => (hu i).fun_mul
      (DifferentiableAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hI.tensor hI).diff i j).fun_mul (hu j))
  rw [fderiv_fun_mul (differentiableAt_const _) hd, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, (hI.tensor hI).quadratic hu hX]
  simp

/-- Infinitesimal preservation of the observer's curvature invariant. -/
theorem killing_restCurvatureSq (G : MetricC3 q (fun z => (q z)⁻¹) x)
    (hb : ContDiffAt ℝ 3 b x) (hK : ∀ᶠ y in 𝓝 x, KillingAt q b y) :
    fderiv ℝ (restCurvatureSq q) x (b x) = 0 := by
  have hM := preserved_metric G hK.self_of_nhds
  have hI := preserved_inverse G hK.self_of_nhds
  rw [riemann_norm]
  refine (hM.tensor (hI.tensor (hI.tensor hI))).quadratic (u := riemannVector q) ?_ ?_
  · rintro ⟨k,l,i,j⟩
    exact G.diff_riemann k l i j
  · rintro ⟨k,l,i,j⟩
    change fderiv ℝ (riemann q (fun z => (q z)⁻¹) k l i j) x (b x) = _
    rw [killing_riemann G hb hK]
    simp only [tensorAction_apply_right]
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply,
      neg_mul, Finset.sum_neg_distrib, riemannVector]
    ring

theorem differentiableAt_restCurvatureSq (G : MetricC3 q (fun z => (q z)⁻¹) x) :
    DifferentiableAt ℝ (restCurvatureSq q) x := by
  unfold restCurvatureSq
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ =>
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ => ?_
  have h := G.metricNear
  exact (((((h.diff k a).fun_mul (h.diffInv l b)).fun_mul
    (h.diffInv i c)).fun_mul (h.diffInv j d)).fun_mul (G.diff_riemann k l i j)).fun_mul
      (G.diff_riemann a b c d)

theorem differentiableAt_shiftCurlSq (G : MetricC3 q (fun z => (q z)⁻¹) x)
    (hα : ContDiffAt ℝ 2 α x) : DifferentiableAt ℝ (shiftCurlSq q α) x := by
  have hu (i j : Fin 3) : DifferentiableAt ℝ (fun y => shiftCurl α y i j) x :=
    (differentiableAt_pd_of_c2 (contDiffAt_pi.mp hα j) i).fun_sub
      (differentiableAt_pd_of_c2 (contDiffAt_pi.mp hα i) j)
  unfold shiftCurlSq
  refine (differentiableAt_const _).fun_mul (DifferentiableAt.fun_sum fun i _ =>
    DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun a _ =>
    DifferentiableAt.fun_sum fun b _ => ?_)
  have h := G.metricNear
  exact (((h.diffInv i a).fun_mul (h.diffInv j b)).fun_mul (hu i j)).fun_mul (hu a b)

end Contractions

end StationaryEnds
