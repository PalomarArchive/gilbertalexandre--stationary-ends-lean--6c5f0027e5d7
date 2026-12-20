module

public import StationaryEnds.BanachFixedPoint

/-!
# The factored solution in an arbitrary Banach scale

The fixed point and its estimates use only the bounded linear maps of
the scale. The radial identities are algebraic over the middle algebra.
In particular neither an inverse estimate for division by the squared
radius nor a Neumann expansion in that quotient is needed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Common

open Set Filter Topology
open scoped ContDiff


open Matrix
open scoped Matrix.Norms.Operator

abbrev Pair (A : Type*) := A × A
abbrev Inner (A : Type*) := Mat A × A

scoped instance completeRing {A : Type*} [NormedCommRing A] [CompleteSpace A] :
    @CompleteSpace (Mat A) (@PseudoMetricSpace.toUniformSpace (Mat A)
      (@SeminormedRing.toPseudoMetricSpace (Mat A) (@NormedRing.toSeminormedRing (Mat A)
        Matrix.linftyOpNormedRing))) :=
  Matrix.instCompleteSpace I I A

scoped instance completeGroup {A : Type*} [NormedCommRing A] [CompleteSpace A] :
    @CompleteSpace (Mat A) (@PseudoMetricSpace.toUniformSpace (Mat A)
      (@SeminormedAddCommGroup.toPseudoMetricSpace (Mat A)
        (@NormedAddCommGroup.toSeminormedAddCommGroup (Mat A)
          Matrix.linftyOpNormedAddCommGroup))) :=
  Matrix.instCompleteSpace I I A

/-- The three algebras, Cartesian derivative maps, coordinate functions
and two radial averaging operators used in the metric contraction. -/
structure Scale where
  U : Type*
  V : Type*
  W : Type*
  [uRing : NormedCommRing U]
  [vRing : NormedCommRing V]
  [wRing : NormedCommRing W]
  [uAlg : NormedAlgebra ℝ U]
  [vAlg : NormedAlgebra ℝ V]
  [wAlg : NormedAlgebra ℝ W]
  [uBanach : CompleteSpace U]
  [vBanach : CompleteSpace V]
  [wBanach : CompleteSpace W]
  up : U →A[ℝ] V
  down : V →A[ℝ] W
  x : I → V
  D : I → U →L[ℝ] V
  d : I → V →L[ℝ] W
  J : V →L[ℝ] V
  L : V →L[ℝ] V

attribute [instance] Scale.uRing Scale.vRing Scale.wRing Scale.uAlg Scale.vAlg Scale.wAlg
  Scale.uBanach Scale.vBanach Scale.wBanach

namespace Scale

variable (S : Scale)

def s := S.x ⬝ᵥ S.x

def X := vecMulVec S.x S.x

def p (u : Pair S.U) := u.1*u.1 + u.2*u.2

def denominator (u : Pair S.U) := 1 + (4:ℝ) • (S.s * S.up (S.p u))

def Euler (a : S.U) := ∑ i, S.x i * S.D i a

def PiU (u : Pair S.U) := (S.up (S.p u) + S.Euler (S.p u)) * Ring.inverse (S.denominator u)

def v (u : Pair S.U) := fun i => (1/2:ℝ) • S.D i (S.p u)

def grad (a : S.U) := fun i => S.D i a

def H (u : Pair S.U) : Mat S.V :=
  vecMulVec (S.grad u.1) (S.grad u.1) + vecMulVec (S.grad u.2) (S.grad u.2) -
    ((4:ℝ) • (S.s * Ring.inverse (S.denominator u))) • vecMulVec (S.v u) (S.v u)

def shift (a : Inner S.V) := S.s • a.1.map S.L + S.L a.2 • S.X

def g (a : Inner S.V) := 1 + S.shift a

def gi (a : Inner S.V) := Ring.inverse (S.g a)

def Wf (a : Inner S.V) := S.s • a.1 + a.2 • S.X

def sigma (a : Inner S.V) := (S.gi a * a.1).trace + a.2

def rhs (u : Pair S.U) (a : Inner S.V) : Inner S.V :=
  (rhsAR S.s S.x (S.PiU u) a.1 (S.g a) (S.gi a) (S.H u),
    rhsZR S.s (S.PiU u) a.2)

def phi (q : Pair S.U × Inner S.V) : Inner S.V :=
  ((S.rhs q.1 q.2).1.map S.J,S.J (S.rhs q.1 q.2).2)

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → Pair S.U}
  {a : E → Inner S.V} {n : ℕ}

lemma p_bound (hu : Bound 1 u) : Bound 2 (fun y => S.p (u y)) :=
  (hu.fst.mul hu.fst).add (hu.snd.mul hu.snd)

lemma up_bound (hu : Bound 1 u) : Bound 2 (fun y => S.up (S.p (u y))) :=
  (S.p_bound hu).clm S.up.toContinuousLinearMap

lemma denominator_bound (hu : Bound 1 u) :
    Bound 0 (fun y => Ring.inverse (S.denominator (u y))) := by
  have h := ((Bound.const S.s).mul (S.up_bound hu)).scale 4
  exact Bound.inv (analyticAt_const.add h.analytic) (by
    change 1 + (4:ℝ) • (S.s * S.up (S.p (u 0))) = 1
    rw [h.at_zero (by decide),add_zero])

lemma Pi_bound (hu : Bound 1 u) : Bound 2 (fun y => S.PiU (u y)) := by
  have he : Bound 2 (fun y => S.Euler (S.p (u y))) :=
    Bound.sum _ fun i => (Bound.const (S.x i)).mul ((S.p_bound hu).clm (S.D i))
  exact ((S.up_bound hu).add he).mul (S.denominator_bound hu)

lemma H_bound (hu : Bound 1 u) : Bound 2 (fun y => S.H (u y)) := by
  have hv (i : I) : Bound 1 (fun y => S.v (u y) i) :=
    (((S.p_bound hu).clm (S.D i)).scale _).shrink (by decide)
  have hs := ((Bound.const S.s).mul (S.denominator_bound hu)).scale 4
  exact Bound.matrix fun i j =>
    (((hu.fst.clm (S.D i)).mul (hu.fst.clm (S.D j))).add
      ((hu.snd.clm (S.D i)).mul (hu.snd.clm (S.D j)))).sub
        (hs.mul ((hv i).mul (hv j)))

lemma shift_bound (ha : Bound n a) : Bound n (fun y => S.shift (a y)) := by
  have h : Bound n (fun y => (a y).1.map S.L) :=
    Bound.matrix fun i j => (ha.fst.entry i j).clm S.L
  have hs := (Bound.const S.s).smul h
  rw [zero_add] at hs
  exact hs.add ((ha.snd.clm S.L).smul (Bound.const S.X))

lemma g_zero : S.g 0 = 1 := by
  simp [g,shift]

lemma g_bound (ha : Bound n a) : Bound 0 (fun y => S.g (a y)) :=
  (Bound.const 1).add ((S.shift_bound ha).shrink (Nat.zero_le n))

lemma gi_bound (ha : Bound n a) (hn : 0 < n) : Bound 0 (fun y => S.gi (a y)) :=
  Bound.inv (S.g_bound ha).analytic (by rw [ha.at_zero hn,S.g_zero])

set_option maxHeartbeats 700000 in
lemma K_bound (hu : Bound 1 u) (ha : Bound 1 a) :
    Bound 2 (fun y => KopR S.s S.x (S.g (a y)) (S.gi (a y)) (S.H (u y))) := by
  have hH := S.H_bound hu
  have hg := S.g_bound ha
  have hi := S.gi_bound ha one_pos
  have hv (i : I) : Bound 2 (fun y => (S.H (u y) *ᵥ S.x) i) :=
    Bound.sum Finset.univ fun j => (hH.entry i j).mul (Bound.const (S.x j))
  have hd : Bound 2 (fun y => S.x ⬝ᵥ (S.H (u y) *ᵥ S.x)) :=
    Bound.sum Finset.univ fun i => (Bound.const (S.x i)).mul (hv i)
  have h₁ : Bound 2 (fun y => vecMulVec S.x (S.H (u y) *ᵥ S.x)) :=
    Bound.matrix fun i j => (Bound.const (S.x i)).mul (hv j)
  have h₂ : Bound 2 (fun y => vecMulVec (S.H (u y) *ᵥ S.x) S.x) :=
    Bound.matrix fun i j => (hv i).mul (Bound.const (S.x j))
  have h₃ := ((hi.mul hH).trace).scale (1/2)
  exact (((((Bound.const S.s).smul hH).add (hd.smul hg)).sub h₁).sub h₂).sub
    (h₃.smul (((Bound.const S.s).smul hg).sub (Bound.const S.X)))

lemma rhs_bound (hu : Bound 1 u) (ha : Bound 1 a) :
    Bound 2 (fun y => S.rhs (u y) (a y)) := by
  have hp := S.Pi_bound hu
  have hs := (Bound.const (E := E) S.s).scale (1/2)
  have hi := S.gi_bound ha one_pos
  have hg := S.g_bound ha
  exact (((hp.scale (-2)).smul hg).sub ((S.K_bound hu ha).scale 4) |>.add
    (hs.smul ((ha.fst.mul hi).mul ha.fst))).pair
      ((hp.scale 2).sub (hs.mul (ha.snd.mul ha.snd)))

lemma matrix_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → Mat F} (h : Bound n A) (L : F →L[ℝ] F) :
    Bound n (fun x => (A x).map L) := by
  apply Bound.matrix
  exact fun i j => (h.entry i j).clm L

lemma phi_bound : Bound 2 S.phi := by
  have hi : Bound 1 (fun q : Pair S.U × Inner S.V => q) := Bound.one analyticAt_id rfl
  have h := S.rhs_bound hi.fst hi.snd
  exact (matrix_map h.fst S.J).pair (h.snd.clm S.J)

end Bounds

/-- The radial averages preserve every linear relation whose
coefficients are homogeneous linear functions of the coordinates. -/
def Radial (R : S.V →L[ℝ] S.V) : Prop :=
  ∀ f : I → S.V, ∑ i, f i * S.x i = 0 → ∑ i, R (f i) * S.x i = 0

def constraint : Set (Inner S.V) :=
  {a | a.1ᵀ = a.1 ∧ a.1 *ᵥ S.x + a.2 • S.x = 0}

lemma closed_constraint : IsClosed S.constraint := by
  have h₁ : Continuous (fun a : Inner S.V => a.1ᵀ) := continuous_fst.matrix_transpose
  have h₂ : Continuous (fun a : Inner S.V => a.1 *ᵥ S.x + a.2 • S.x) := by
    exact (continuous_fst.matrix_mulVec continuous_const).add (continuous_snd.smul continuous_const)
  exact (isClosed_eq h₁ continuous_fst).inter (isClosed_eq h₂ continuous_const)

lemma zero_mem : 0 ∈ S.constraint := by simp [constraint]

lemma preserves {R : S.V →L[ℝ] S.V} (hR : S.Radial R) {a : Inner S.V}
    (ha : a ∈ S.constraint) : (a.1.map R,R a.2) ∈ S.constraint := by
  refine ⟨?_,?_⟩
  · simp only [← Matrix.transpose_map,ha.1]
  change a.1.map R *ᵥ S.x + R a.2 • S.x = 0
  funext i
  have he := congrFun ha.2 i
  have hz : ∑ j, (a.1 i j + if i = j then a.2 else 0) * S.x j = 0 := by
    simpa [add_mul,Finset.sum_add_distrib,ite_mul] using
      (show ∑ j, a.1 i j * S.x j + a.2 * S.x i = 0 from he)
  simpa [Matrix.mulVec,dotProduct,apply_ite R,add_mul,Finset.sum_add_distrib,ite_mul] using
    hR _ hz

lemma g_eq (a : Inner S.V) : S.g a = gmR S.s S.x (a.1.map S.L) (S.L a.2) := by
  rw [g,shift,gmR,X,add_assoc]

lemma gauge (hL : S.Radial S.L) {a : Inner S.V} (ha : a ∈ S.constraint) :
    S.g a *ᵥ S.x = S.x := by
  have he := (S.preserves hL ha).2
  change a.1.map S.L *ᵥ S.x + S.L a.2 • S.x = 0 at he
  rw [S.g_eq,gmR_mulVec S.s _ S.x _ rfl,he,smul_zero,add_zero]

lemma g_symm {a : Inner S.V} (ha : a ∈ S.constraint) : (S.g a)ᵀ = S.g a := by
  simp only [g,shift,X,transpose_add,transpose_one,transpose_smul,
    ← Matrix.transpose_map,ha.1,transpose_vecMulVec]

lemma gi_symm {a : Inner S.V} (ha : a ∈ S.constraint) : (S.gi a)ᵀ = S.gi a := by
  rw [gi,← nonsing_inv_eq_ringInverse,transpose_nonsing_inv,S.g_symm ha]

lemma H_symm (u : Pair S.U) : (S.H u)ᵀ = S.H u := by
  simp only [H,transpose_sub,transpose_add,transpose_smul,transpose_vecMulVec]

lemma rhs_symm (u : Pair S.U) {a : Inner S.V} (ha : a ∈ S.constraint) :
    (S.rhs u a).1ᵀ = (S.rhs u a).1 := by
  simp only [rhs,rhsAR,KopR,transpose_sub,transpose_add,transpose_smul,transpose_mul,
    transpose_vecMulVec,S.H_symm,S.g_symm ha,S.gi_symm ha,ha.1,Matrix.mul_assoc]
  abel_nf

lemma rhs_preserves (hL : S.Radial S.L) (u : Pair S.U) {a : Inner S.V}
    (ha : a ∈ S.constraint) (hg : IsUnit (S.g a)) : S.rhs u a ∈ S.constraint := by
  refine ⟨S.rhs_symm u ha,?_⟩
  have he := (S.preserves hL ha).2
  change a.1.map S.L *ᵥ S.x + S.L a.2 • S.x = 0 at he
  have hi : S.gi a * gmR S.s S.x (a.1.map S.L) (S.L a.2) = 1 := by
    rw [← S.g_eq,gi,Ring.inverse_mul_cancel _ hg]
  have hh := radial_defect_identity S.s (S.PiU u) a.2 (S.L a.2) S.x a.1
    (a.1.map S.L) (S.gi a) (S.H u) rfl hi
  rw [← S.g_eq,ha.2,he,mulVec_zero,mulVec_zero,add_zero,smul_zero] at hh
  exact hh

theorem solve (hJ : S.Radial S.J) (hL : S.Radial S.L) :
    ∃ a : Pair S.U → Inner S.V, Bound 2 a ∧
      ∀ᶠ u in 𝓝 0, S.phi (u,a u) = a u ∧ a u ∈ S.constraint := by
  refine constrained_fixed S.phi_bound S.closed_constraint S.zero_mem ?_
  have hi : Bound 1 (fun q : Pair S.U × Inner S.V => q) := Bound.one analyticAt_id rfl
  filter_upwards [Bound.units (S.g_bound hi.snd).analytic S.g_zero] with q hq ha
  exact S.preserves hJ (S.rhs_preserves hL _ ha hq)

lemma W_bound {a : Pair S.U → Inner S.V} (ha : Bound 2 a) :
    Bound 2 (fun u => S.Wf (a u)) :=
  ((Bound.const S.s).smul ha.fst).add (ha.snd.smul (Bound.const S.X))

lemma sigma_bound {a : Pair S.U → Inner S.V} (ha : Bound 2 a) :
    Bound 2 (fun u => S.sigma (a u)) :=
  ((S.gi_bound ha (by decide)).mul ha.fst).trace.add ha.snd

lemma inverse_gauge (hL : S.Radial S.L) {a : Inner S.V} (ha : a ∈ S.constraint)
    (hi : IsUnit (S.g a)) : S.gi a *ᵥ S.x = S.x := by
  have he := congrArg (S.gi a *ᵥ ·) (S.gauge hL ha)
  rw [mulVec_mulVec,gi,Ring.inverse_mul_cancel _ hi,one_mulVec] at he
  exact he.symm

lemma W_gauge {a : Inner S.V} (ha : a ∈ S.constraint) : S.Wf a *ᵥ S.x = 0 := by
  have he := congrArg (S.s • ·) ha.2
  rw [smul_add,smul_comm S.s,smul_zero] at he
  rw [Wf,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,X,vecMulVec_mulVec,
    op_smul_eq_smul]
  exact he

end Scale

end StationaryEnds.Common
