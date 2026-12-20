module

public import StationaryEnds.CommonFunctions
public import StationaryEnds.CurvedSpacetimeLift

/-!
# Ordinary Cartesian equations for the common Banach scale

Evaluating the solution gives the metric equation entry by entry,
including the factored trace. The potential source is the exact
difference of the Cartesian and covariant Laplacians plus the
Einstein–Ernst coefficient.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Common

open Set Filter Topology
open scoped ContDiff


open Matrix
open scoped Matrix.Norms.Operator

namespace Scale.Functions

variable {S : Scale} (M : S.Functions) {x : Point} {a : Inner S.V} {u : Pair S.U}

def ev₁ (x : Point) : S.V →ₐ[ℝ] ℝ := (M.ev x).comp S.down.toAlgHom

def ev₂ (x : Point) : S.U →ₐ[ℝ] ℝ := (M.ev₁ x).comp S.up.toAlgHom

def pot (f : S.U) (x : Point) := M.ev₂ x f

def mat (A : Mat S.V) (x : Point) : Mat ℝ := A.map (M.ev₁ x)

lemma entry (A : Mat S.V) (x : Point) (i j : I) : M.mat A x i j = M.ev₁ x (A i j) := rfl

lemma coord₁ (hx : x ∈ M.B) (i : I) : M.ev₁ x (S.x i) = x i := M.coord _ hx _

lemma sq (hx : x ∈ M.B) : M.ev₁ x S.s = sqR x := by
  simp [Scale.s,dotProduct,map_sum,M.coord₁ hx,sqR,pow_two]

lemma lower (hx : x ∈ M.B) (f : S.V) (i : I) :
    pd i (fun z => M.ev₁ z f) x = M.ev x (S.d i f) := M.low _ hx _ _

lemma upper (hx : x ∈ M.B) (f : S.U) (i : I) :
    pd i (M.pot f) x = M.ev₁ x (S.D i f) := M.high _ hx _ _

lemma double (hx : x ∈ M.B) (f : S.U) (i j : I) :
    pd i (pd j (M.pot f)) x = M.ev x (S.d i (S.D j f)) := by
  have he : pd j (M.pot f) =ᶠ[𝓝 x] fun z => M.ev₁ z (S.D j f) :=
    (M.domain.eventually_mem hx).mono fun _ hz => M.upper hz f j
  rw [pd_congr he,M.lower hx]

lemma p (f : Pair S.U) : (fun x => M.ev₂ x (S.p f)) = ernstPF (M.pot f.1) (M.pot f.2) := by
  ext z
  simp [Scale.p,ernstPF,pot,pow_two]

lemma p_val (f : Pair S.U) (x : Point) :
    M.ev₁ x (S.up (S.p f)) = ernstPF (M.pot f.1) (M.pot f.2) x := congrFun (M.p f) x

lemma p_grad (hx : x ∈ M.B) (f : Pair S.U) (i : I) :
    M.ev₁ x (S.D i (S.p f)) = pd i (ernstPF (M.pot f.1) (M.pot f.2)) x := by
  rw [← M.p f]
  exact (M.upper hx _ _).symm

lemma inv (hx : x ∈ M.B) (h : S.MetricAt u a) :
    M.ev₁ x (Ring.inverse (S.denominator u)) =
      (1 + 4 * sqR x * ernstPF (M.pot u.1) (M.pot u.2) x)⁻¹ := by
  have he := congrArg (M.ev₁ x) h.denominator
  rw [map_mul,map_one] at he
  have hn : M.ev₁ x (S.denominator u) =
      1 + 4 * sqR x * ernstPF (M.pot u.1) (M.pot u.2) x := by
    rw [Scale.denominator,map_add,map_one,map_smul,map_mul,M.sq hx,M.p_val,
      smul_eq_mul,mul_assoc]
  rw [hn] at he
  exact eq_inv_of_mul_eq_one_left he

lemma pi (hx : x ∈ M.B) (h : S.MetricAt u a) :
    M.ev₁ x (S.PiU u) = ernstPiF (M.pot u.1) (M.pot u.2) x := by
  simp only [PiU,Euler,map_mul,map_add,map_sum,M.coord₁ hx,M.p_val,M.p_grad hx,
    M.inv hx h,ernstPiF,div_eq_mul_inv]

lemma H (hx : x ∈ M.B) (h : S.MetricAt u a) :
    M.mat (S.H u) x = ernstHF (M.pot u.1) (M.pot u.2) x := by
  ext i j
  simp only [entry,Scale.H,vecMulVec_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,map_sub,map_add,map_mul,Scale.v,map_smul,M.sq hx,M.inv hx h,M.p_grad hx,
    Scale.grad,← M.upper hx,ernstHF]
  ring

lemma mul (x : Point) (A B : Mat S.V) : M.mat (A*B) x = M.mat A x * M.mat B x := by
  ext i j
  simp only [entry,Matrix.mul_apply,map_sum,map_mul]

lemma one_mat (x : Point) : M.mat (1:Mat S.V) x = 1 :=
  Matrix.map_one _ (map_zero (M.ev₁ x)) (map_one (M.ev₁ x))

lemma gi (x : Point) (h : S.MetricAt u a) : M.mat (S.gi a) x = (M.mat (S.g a) x)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← M.mul,h.inverse,M.one_mat]

lemma trace_mul (x : Point) (A B : Mat S.V) :
    M.ev₁ x (A*B).trace = (M.mat A x * M.mat B x).trace := by
  rw [← M.mul,Matrix.trace,Matrix.trace,map_sum]
  rfl

lemma K (hx : x ∈ M.B) (h : S.MetricAt u a) :
    M.mat (KopR S.s S.x (S.g a) (S.gi a) (S.H u)) x =
      radialKF x (M.mat (S.g a) x) (ernstHF (M.pot u.1) (M.pot u.2) x) := by
  rw [mat,map_KopR,M.sq hx,show M.ev₁ x ∘ S.x = x from funext fun i => M.coord₁ hx i]
  change KopR _ _ _ (M.mat (S.gi a) x) (M.mat (S.H u) x) = _
  rw [M.gi x h,M.H hx h]
  rfl

lemma radial_rhs (hx : x ∈ M.B) (h : S.MetricAt u a) :
    M.mat (S.Q u a) x = metricRHS (M.pot u.1) (M.pot u.2)
      (M.mat (S.g a) x) (M.mat (S.Wf a) x) x := by
  have he (A B : Mat S.V) (i j : I) :
      M.ev₁ x ((A*B) i j) = (M.mat A x * M.mat B x) i j :=
    congrArg (fun C => C i j) (M.mul x A B)
  have hk := M.K hx h
  ext i j
  change M.ev₁ x (S.Q u a i j) = _
  simp only [Scale.Q,Scale.X,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    map_add,map_smul,map_mul,map_sub,M.sq hx,M.pi hx h,vecMulVec_apply,M.coord₁ hx,he,
    metricRHS,← entry,M.mul,M.gi x h,hk]

lemma Emat (hx : x ∈ M.B) (G : Mat S.V) :
    eulerMat (M.mat G) x = (G.map S.E).map (M.ev x) := by
  ext i j
  simp only [eulerMat_apply,entry,M.lower hx,Matrix.map_apply,E_apply,map_sum,map_mul,
    M.coord x hx]

lemma W (hx : x ∈ M.B) (h : S.MetricAt u a) :
    eulerMat (M.mat (S.g a)) x = M.mat (S.Wf a) x := by
  rw [M.Emat hx,h.W]
  rfl

lemma metric_equation (hx : x ∈ M.B) (h : S.MetricAt u a) :
    eulerMat (eulerMat (M.mat (S.g a))) x - eulerMat (M.mat (S.g a)) x =
      metricRHS (M.pot u.1) (M.pot u.2) (M.mat (S.g a) x)
        (eulerMat (M.mat (S.g a)) x) x := by
  have hh : eulerMat (M.mat (S.g a)) =ᶠ[𝓝 x] M.mat (S.Wf a) :=
    (M.domain.eventually_mem hx).mono fun _ hz => M.W hz h
  have he : eulerMat (eulerMat (M.mat (S.g a))) x = eulerMat (M.mat (S.Wf a)) x := by
    ext i j
    rw [eulerMat_apply,eulerMat_apply]
    exact Finset.sum_congr rfl fun l _ => congrArg (x l * ·)
      (pd_congr (hh.fun_comp (fun A : Mat ℝ => A i j)) l)
  rw [he,M.W hx h,← M.radial_rhs hx h,M.Emat hx]
  have hh' := h.radial
  ext i j
  have hz := congrArg (fun A : Mat S.W => M.ev x (A i j)) hh'
  rw [Matrix.sub_apply,map_sub] at hz
  exact hz

lemma gauge (hx : x ∈ M.B) (h : S.MetricAt u a) : M.mat (S.g a) x *ᵥ x = x := by
  ext i
  have he := congrArg (fun y : I → S.V => M.ev₁ x (y i)) h.gauge
  simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,M.coord₁ hx,entry] using he

lemma trace (hx : x ∈ M.B) (h : S.MetricAt u a) :
    ((M.mat (S.g a) x)⁻¹ * eulerMat (M.mat (S.g a)) x).trace =
      sqR x * M.ev₁ x (S.sigma a) := by
  rw [M.W hx h,← M.gi _ h,← M.trace_mul,h.trace,map_mul,M.sq hx]

lemma coefficient (hx : x ∈ M.B) (h : S.MetricAt u a) :
    M.ev x (S.coeff u a) =
      4*(ernstPiF (M.pot u.1) (M.pot u.2) x +
        sqR x*((M.mat (S.g a) x)⁻¹ * ernstHF (M.pot u.1) (M.pot u.2) x).trace) -
        M.ev₁ x (S.sigma a) / 2 := by
  change M.ev₁ x ((2:ℝ) • S.tau u a - (1/2:ℝ) • S.sigma a) = _
  rw [map_sub,map_smul,map_smul,tau,map_smul,map_add,map_mul,M.pi hx h,M.sq hx,
    M.trace_mul,M.gi _ h,M.H hx h]
  simp only [smul_eq_mul]
  ring

lemma shift_symm (h : S.MetricAt u a) (i j : I) :
    S.shift a i j = S.shift a j i := by
  have he : (S.shift a)ᵀ = S.shift a := by
    have he := h.symmetric
    rw [Scale.g,transpose_add,transpose_one,add_right_inj] at he
    exact he
  exact congrArg (fun G : Mat S.V => G j i) he

lemma dmat (hx : x ∈ M.B) (h : S.MetricAt u a) (i j k : I) :
    dMat (M.mat (S.g a)) i x j k = M.ev x (S.d i (S.shift a k j)) := by
  simp only [dMat,Matrix.of_apply,entry,g,Matrix.add_apply,map_add]
  have he (z : Point) : M.ev₁ z ((1:Mat S.V) j k) = (1:Mat ℝ) j k :=
    congrArg (fun G : Mat ℝ => G j k) (M.one_mat z)
  simp_rw [he]
  rw [pd_const_add,M.lower hx,shift_symm h j k]

lemma chr (hx : x ∈ M.B) (h : S.MetricAt u a) (k i j : I) :
    christoffel (M.mat (S.g a)) (fun z => (M.mat (S.g a) z)⁻¹) k i j x =
      M.ev x (S.Γ a k i j) := by
  rw [christoffel,chrAt,Scale.Γ,map_smul,smul_eq_mul,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul,map_sub,map_add,M.dmat hx h,M.dmat hx h,M.dmat hx h,shift_symm h j i,← M.gi x h]
  rfl

lemma lap (hx : x ∈ M.B) (f : S.U) :
    flatLap (M.pot f) x = M.ev x (S.lap f) := by
  simp only [flatLap,Scale.lap,map_sum,M.double hx]

lemma lapG (hx : x ∈ M.B) (h : S.MetricAt u a) (f : S.U) :
    covLap (M.mat (S.g a)) (fun z => (M.mat (S.g a) z)⁻¹) (M.pot f) x =
      M.ev x (S.lapG a f) := by
  simp only [covLap,covLapAt,covHessAt,smul_eq_mul,Scale.lapG,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_sub,map_sum,M.double hx]
  have hh : (M.mat (S.g a) x)⁻¹ i j = M.ev x (S.down (S.gi a i j)) := by
    rw [← M.gi _ h]; rfl
  rw [hh]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul,← M.chr hx h,M.upper hx]
  rfl

def linearPart (a : Inner S.V) (u : Pair S.U) (x : Point) :=
  4*(ernstPiF (M.pot u.1) (M.pot u.2) x +
    sqR x*((M.mat (S.g a) x)⁻¹ * ernstHF (M.pot u.1) (M.pot u.2) x).trace) -
    M.ev₁ x (S.sigma a) / 2

def forcing (a : Inner S.V) (u : Pair S.U) (f : S.U) (x : Point) :=
  M.linearPart a u x * M.pot f x +
    (flatLap (M.pot f) x - covLap (M.mat (S.g a))
      (fun z => (M.mat (S.g a) z)⁻¹) (M.pot f) x)

lemma forcing_eval (hx : x ∈ M.B) (h : S.MetricAt u a) (f : S.U) :
    M.ev x (S.coeff u a * S.down (S.up f) + S.defect a f) = M.forcing a u f x := by
  rw [Scale.defect_eq,map_add,map_mul,map_sub,M.coefficient hx h,
    ← M.lap hx,← M.lapG hx h]
  rfl

lemma source {A : Pair S.U → Inner S.V} (hx : x ∈ M.B) (h : S.MetricAt u (A u)) :
    (M.ev x (S.source A u).1,M.ev x (S.source A u).2) =
      (M.forcing (A u) u u.1 x,M.forcing (A u) u u.2 x) :=
  Prod.ext (M.forcing_eval hx h u.1) (M.forcing_eval hx h u.2)

lemma coercive (hs : ‖S.shift a‖ * ‖(1:S.V)‖ ≤ 1/6) (x y : Point) :
    (1/2:ℝ) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M.mat (S.g a) x *ᵥ y) := by
  apply quad_ge_of_near_one
  intro i j
  have he : M.mat (S.g a) x i j - (1 : Mat ℝ) i j = M.ev₁ x (S.shift a i j) := by
    rw [← M.one_mat x,entry,entry,g,Matrix.add_apply,map_add,add_sub_cancel_left]
  rw [he,← Real.norm_eq_abs]
  refine (AlgHom.norm_apply_le_self_mul_norm_one (M.ev₁ x) _).trans ?_
  exact (mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_linfty_opNorm _ i j)
    (norm_nonneg _)).trans hs

lemma positive (h : S.MetricAt u a) (hs : ‖S.shift a‖ * ‖(1:S.V)‖ ≤ 1/6)
    (x : Point) : (M.mat (S.g a) x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,mat,← Matrix.transpose_map,
      h.symmetric]
  intro y hy
  have hz : 0 < y ⬝ᵥ y := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hy))
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos (by norm_num) hz) (M.coercive hs x y)

structure SolutionAt (u : Pair S.U) (A : Pair S.U → Inner S.V) (x : Point) : Prop where
  positive : (M.mat (S.g (A u)) x).PosDef
  gauge : M.mat (S.g (A u)) x *ᵥ x = x
  W : eulerMat (M.mat (S.g (A u))) x = M.mat (S.Wf (A u)) x
  trace : ((M.mat (S.g (A u)) x)⁻¹ * eulerMat (M.mat (S.g (A u))) x).trace =
    sqR x * M.ev₁ x (S.sigma (A u))
  metric : eulerMat (eulerMat (M.mat (S.g (A u)))) x - eulerMat (M.mat (S.g (A u))) x =
    metricRHS (M.pot u.1) (M.pot u.2) (M.mat (S.g (A u)) x)
      (eulerMat (M.mat (S.g (A u))) x) x
  source : (M.ev x (S.source A u).1,M.ev x (S.source A u).2) =
    (M.forcing (A u) u u.1 x,M.forcing (A u) u u.2 x)

/-- Analytic solution for function algebras, with the radial metric
equation and both components of the nonlinear source evaluated in
ordinary coordinates. Apply `Bound.estimates` for the simultaneous
size and Lipschitz bounds. -/
theorem common : ∃ A : Pair S.U → Inner S.V,
    Bound 2 A ∧ Bound 2 (S.output A) ∧ Bound 3 (S.source A) ∧
    ∀ᶠ u in 𝓝 0, S.MetricAt u (A u) ∧ ∀ x ∈ M.B, M.SolutionAt u A x := by
  obtain ⟨A,hA,ho,hf,he⟩ := M.laws.solution
  have hs := S.shift_bound hA
  have ht := hs.analytic.continuousAt.tendsto.norm.mul_const ‖(1:S.V)‖
  rw [hs.at_zero (by decide),norm_zero,zero_mul] at ht
  refine ⟨A,hA,ho,hf,?_⟩
  filter_upwards [he,ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/6))]
    with u hu h
  exact ⟨hu,fun x hx => ⟨M.positive hu h.le x,M.gauge hx hu,M.W hx hu,M.trace hx hu,
    M.metric_equation hx hu,M.source hx hu⟩⟩

end Scale.Functions

end StationaryEnds.Common
