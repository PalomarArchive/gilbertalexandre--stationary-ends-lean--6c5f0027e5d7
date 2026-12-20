module

public import StationaryEnds.Completion.PuncturedInterpolation
public import StationaryEnds.Completion.EinsteinErnstDilation

/-!
# Weighted matrix and radial Euler estimates

Entrywise calculus for weighted products, inverse metrics and the radial
curvature projection. The Euler integration theorems are applied on germs
and keep the full degree-two term in the second pass.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Punctured

open Matrix Ernst

/-- Componentwise weighted control in the fixed Euclidean chart. -/
def MatDecay (p : ℝ) (M : MetricField) : Prop :=
  ∀ i j, Decay p (fun x => M x i j)

variable {a b R : ℝ} {f g : Scalar} {M N : MetricField}

theorem Decay.limit_of_sub {c : ℝ} (hf : Decay a (fun x => f x - c)) (ha : 0 < a) :
    Tendsto f (𝓝[≠] 0) (𝓝 c) := by
  have h := (hf.tendsto_zero ha).add_const c
  simpa only [zero_add,sub_add_cancel] using h

theorem Decay.of_mul (hf : Decay a f) (hg : Decay b g) {c : ℝ} (h : c ≤ a+b) :
    Decay c (fun x => f x * g x) := (hf.mul hg).weaken h

theorem Decay.prod_sub {f g h k : Scalar} (hf : Decay a (fun x => f x - h x))
    (hg : Decay b g) (hh : Decay b h) (hk : Decay a (fun x => g x - k x)) :
    Decay (a+b) (fun x => f x * g x - h x * k x) := by
  have h' := (hf.mul hg).add (hh.of_mul hk (by linarith))
  exact h'.congr (Eventually.of_forall fun _ => by ring)

namespace MatDecay

theorem congr (h : MatDecay a M) (he : N =ᶠ[𝓝[≠] 0] M) : MatDecay a N :=
  fun i j => (h i j).congr (he.mono (fun _ hx => congrArg (fun A : Mat3 => A i j) hx))

theorem weaken (h : MatDecay a M) (hle : b ≤ a) : MatDecay b M :=
  fun i j => (h i j).weaken hle

theorem const (A : Mat3) : MatDecay 0 (fun _ => A) := fun _ _ => Decay.const _

theorem add (h : MatDecay a M) (k : MatDecay a N) :
    MatDecay a (fun x => M x + N x) := fun i j => (h i j).add (k i j)

theorem sub (h : MatDecay a M) (k : MatDecay a N) :
    MatDecay a (fun x => M x - N x) := fun i j => (h i j).sub (k i j)

theorem mul (h : MatDecay a M) (k : MatDecay b N) :
    MatDecay (a+b) (fun x => M x * N x) := by
  intro i j
  exact Decay.sum (F := fun l x => M x i l * N x l j) (fun l => (h i l).mul (k l j))

theorem of_mul (h : MatDecay a M) (k : MatDecay b N) {c : ℝ} (hle : c ≤ a+b) :
    MatDecay c (fun x => M x * N x) := (h.mul k).weaken hle

theorem smul (h : MatDecay a M) (hf : Decay b f) :
    MatDecay (b+a) (fun x => f x • M x) := fun i j => hf.mul (h i j)

theorem of_smul (h : MatDecay a M) (hf : Decay b f) {c : ℝ} (hle : c ≤ b+a) :
    MatDecay c (fun x => f x • M x) := (h.smul hf).weaken hle

theorem const_smul (h : MatDecay a M) (c : ℝ) : MatDecay a (fun x => c • M x) :=
  fun i j => (h i j).const_mul c

theorem trace (h : MatDecay a M) : Decay a (fun x => (M x).trace) := by
  exact Decay.sum (F := fun i x => M x i i) (fun i => h i i)

theorem entries (h : MatDecay a M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[≠] (0:R3), Entries (M x) (C*‖x‖^a) := by
  obtain ⟨C,hC,hb⟩ := Decay.common (F := fun p : Fin 3 × Fin 3 => fun x => M x p.1 p.2)
    (fun p => h p.1 p.2)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with x hx
  exact ⟨by positivity, fun i j => hx (i,j)⟩

theorem XX : MatDecay 2 (fun x => vecMulVec (vec x) (vec x)) := by
  intro i j
  exact (Decay.coord i).of_mul (Decay.coord j) (by norm_num)

theorem projection (h : MatDecay 0 M) :
    MatDecay 2 (fun x => ‖x‖^2 • M x - vecMulVec (vec x) (vec x)) :=
  (h.of_smul Decay.radial_square (by norm_num : (2:ℝ) ≤ 2+0)).sub XX

theorem K {G I : MetricField} (h : MatDecay a M)
    (hb : ∀ᶠ y in 𝓝[≠] (0:R3), Entries (G y) 2 ∧ Entries (I y) 2) :
    MatDecay (a+2) (fun x => KopR (‖x‖^2) (vec x) (G x) (I x) (M x)) := by
  obtain ⟨C,hC,hM⟩ := h.entries
  intro i j
  refine ⟨52*C,by positivity,?_⟩
  filter_upwards [hM,hb,eventually_norm_pos] with x hx hg hp
  rw [Real.rpow_add hp,Real.rpow_two,← mul_assoc,mul_assoc (52:ℝ) C]
  exact (K_le hx hg.1 hg.2 x).le i j

theorem limit (h : MatDecay a (fun x => M x - 1)) (ha : 0 < a) (i j : Fin 3) :
    Tendsto (fun x => M x i j) (𝓝[≠] 0) (𝓝 ((1:Mat3) i j)) :=
  Decay.limit_of_sub (h i j) ha

theorem entries_pair {G I : MetricField} (hg : MatDecay a (fun x => G x - 1))
    (ha : 0 < a) (hgi : ∀ᶠ x in 𝓝[≠] (0:R3), G x * I x = 1) :
    ∀ᶠ x in 𝓝[≠] (0:R3), Entries (G x) 2 ∧ Entries (I x) 2 := by
  have h : ∀ᶠ x in 𝓝[≠] (0:R3), ∀ i j, |G x i j - (1:Mat3) i j| ≤ 1/6 := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    exact ((hg.limit ha i j).eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/6))).mono
      (fun _ hx => by simpa only [Real.dist_eq] using (mem_ball.mp hx).le)
  filter_upwards [h,hgi] with x hx he
  exact inverse_near_identity he ⟨by norm_num,hx⟩

theorem inv_sub {G I : MetricField} (hg : MatDecay a (fun x => G x - 1))
    (hi : MatDecay 0 I) (hgi : ∀ᶠ x in 𝓝[≠] (0:R3), G x * I x = 1) :
    MatDecay a (fun x => I x - 1) := by
  refine ((hg.of_mul hi (by linarith : a ≤ a+0)).const_smul (-1)).congr ?_
  filter_upwards [hgi] with x hx
  rw [sub_mul,hx,one_mul,neg_one_smul,neg_sub]

end MatDecay

/-- The punctured Euler differential operator, with no extension value
specified for its scalar argument. -/
noncomputable def euler (f : Scalar) (x : R3) : ℝ := fderiv ℝ f x x

theorem euler_regular (hf : ContDiffOn ℝ 2 f (punct R)) :
    ContDiffOn ℝ 1 (euler f) (punct R) :=
  (hf.fderiv_of_isOpen (isOpen_punct _) (m := 1) (by norm_num)).clm_apply contDiffOn_id

theorem euler_decay (hR : 0 < R) (hf : DifferentiableOn ℝ f (punct R))
    (hd : ∀ i, Decay a (dd i f)) : Decay (a+1) (euler f) := by
  have h := decay_gradient hR hf hd
  refine (h.mul (Decay.radius 1)).of_le ?_
  exact Eventually.of_forall fun x => by
    rw [Real.rpow_one,abs_of_nonneg (by positivity : 0 ≤ ‖fderiv ℝ f x‖ * ‖x‖),← Real.norm_eq_abs]
    exact (fderiv ℝ f x).le_opNorm _

theorem euler_sublinear (hf : Decay (3/2) f) :
    Tendsto (fun x : R3 => ‖x‖⁻¹ * ‖f x‖) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [Real.rpow_neg_one,Real.norm_eq_abs] using
    ((Decay.radius (-1)).mul hf.abs).tendsto_zero (by norm_num)

theorem euler_quadratic_gain {c : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (punct R)) (h0 : Tendsto f (𝓝[≠] 0) (𝓝 c))
    (he : Decay 2 (euler f)) : Decay 2 (fun x => f x - c) := by
  obtain ⟨C,hC,h⟩ := he
  obtain ⟨r,hr,hb⟩ := punct_of_eventually (h.and (eventually_punct hR))
  have hs : (punct r : Set R3) ⊆ punct R := fun _ hx => (hb _ hx).2
  have hd := (hf.differentiableOn (by norm_num)).mono hs
  have ha (y : R3) (hy : y ∈ punct r) : ‖euler f y‖ ≤ C*‖y‖^2 := by
    simpa only [Real.norm_eq_abs,Real.rpow_two] using (hb y hy).1
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [eventually_punct hr] with x hx
  rw [Real.rpow_two, ← Real.norm_eq_abs]
  exact euler_quad_gain (g' := fderiv ℝ f)
    (fun _ hy => (hd.differentiableAt ((isOpen_punct _).mem_nhds hy)).hasFDerivAt)
    (fun _ _ => rfl) ((euler_regular hf).continuousOn.mono hs) ha h0 hx

theorem euler_minus_one_gain (hR : 0 < R) (hf : ContDiffOn ℝ 1 f (punct R))
    (hc : Decay (3/2) f) (hE : EqOn (fun x => euler f x - f x) g (punct R))
    (hg : Decay 2 g) : Decay 2 f := by
  obtain ⟨C,hC,h⟩ := hg
  obtain ⟨r,hr,hb⟩ := punct_of_eventually (h.and (eventually_punct hR))
  have hs : (punct r : Set R3) ⊆ punct R := fun _ hx => (hb _ hx).2
  have hd := (hf.differentiableOn one_ne_zero).mono hs
  have ha (y : R3) (hy : y ∈ punct r) : ‖g y‖ ≤ C*‖y‖^2 := by
    simpa only [Real.norm_eq_abs,Real.rpow_two] using (hb y hy).1
  have hcont : ContinuousOn g (punct r) :=
    (((hf.continuousOn_fderiv_of_isOpen (isOpen_punct _) le_rfl).clm_apply continuousOn_id).sub
      hf.continuousOn).congr hE.symm |>.mono hs
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_punct hr] with x hx
  rw [Real.rpow_two,← Real.norm_eq_abs]
  exact radial_ode_quad_gain (W' := fderiv ℝ f)
    (fun _ hy => (hd.differentiableAt ((isOpen_punct _).mem_nhds hy)).hasFDerivAt)
    (fun _ hy => hE (hs hy)) hcont ha (euler_sublinear hc) hx

theorem euler_minus_one_leading {L : Scalar} (hR : 0 < R)
    (hf : ContDiffOn ℝ 1 f (punct R)) (hc : Decay (3/2) f)
    (hE : EqOn (fun x => euler f x - f x) g (punct R)) (hg : Decay 2 g)
    (hL : ∀ (t : ℝ) (x : R3), L (t • x) = t^2 * L x)
    (h3 : Decay 3 (fun x => g x - L x)) : Decay 3 (fun x => f x - L x) := by
  obtain ⟨C,-,h⟩ := hg
  obtain ⟨D,hD,h'⟩ := h3
  obtain ⟨r,hr,hb⟩ := punct_of_eventually ((h.and h').and (eventually_punct hR))
  have hs : (punct r : Set R3) ⊆ punct R := fun _ hx => (hb _ hx).2
  have hd := (hf.differentiableOn one_ne_zero).mono hs
  have ha (y : R3) (hy : y ∈ punct r) : ‖g y‖ ≤ C*‖y‖^2 := by
    simpa only [Real.norm_eq_abs,Real.rpow_two] using (hb y hy).1.1
  have h3' (y : R3) (hy : y ∈ punct r) : ‖g y - L y‖ ≤ D*‖y‖^3 := by
    rw [Real.norm_eq_abs,← show ‖y‖^(3:ℝ) = ‖y‖^3 by norm_cast]
    exact (hb y hy).1.2
  have hcont : ContinuousOn g (punct r) :=
    (((hf.continuousOn_fderiv_of_isOpen (isOpen_punct _) le_rfl).clm_apply continuousOn_id).sub
      hf.continuousOn).congr hE.symm |>.mono hs
  refine ⟨D/2,by positivity,?_⟩
  filter_upwards [eventually_punct hr] with x hx
  rw [show ‖x‖^(3:ℝ) = ‖x‖^3 by norm_cast,← Real.norm_eq_abs]
  exact radial_ode_leading_gain (W' := fderiv ℝ f) (L := L)
    (fun _ hy => (hd.differentiableAt ((isOpen_punct _).mem_nhds hy)).hasFDerivAt)
    (fun _ hy => hE (hs hy)) hcont ha (euler_sublinear hc) hL h3' hx

end Punctured

end StationaryEnds.Completion.Coupled
