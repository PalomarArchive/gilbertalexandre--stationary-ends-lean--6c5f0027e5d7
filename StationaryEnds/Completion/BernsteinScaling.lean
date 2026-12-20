module

public import StationaryEnds.Completion.BernsteinSystem

/-!
# Scale-invariant exterior derivative estimates

On balls of radius half the distance to the origin, the homogeneous
coefficient estimates become uniform bounds for the rescaled equations.
The interior gradient theorem gains one differentiated growth rate.
Iteration on the prolonged systems gives all Fréchet derivative bounds.
-/

@[expose] public section

namespace StationaryEnds.Completion.Bernstein

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open scoped ContDiff


open ADM (infinity)

noncomputable def size (y : R3) : ℝ := ‖y‖ / 2
noncomputable def zoom (y z : R3) : R3 := y + size y • z
noncomputable def pull (y : R3) (u : Scalar) : Scalar := u ∘ zoom y
noncomputable def frame {ι : Type} (y : R3) (f : Vector ι) : Vector ι :=
  fun k => pull y (f k)
noncomputable def operator (y : R3) (a : Coeff) : Coeff :=
  fun i j => pull y (a i j)

variable {p q : ℝ} {x y z : R3} {u v : Scalar} {ι : Type} {f : Vector ι} {a : Coeff}

theorem size_positive : ∀ᶠ y in infinity, 0 < size y :=
  exterior_positive.mono fun _ h => half_pos h

theorem zoom_annulus (y : R3) (hz : z ∈ closedBall (0:R3) 1) :
    size y ≤ ‖zoom y z‖ ∧ ‖zoom y z‖ ≤ 3 * size y := by
  rw [mem_closedBall_zero_iff] at hz
  have hx : ‖size y • z‖ ≤ size y := by
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ size y by unfold size; positivity)]
    exact mul_le_of_le_one_right (by unfold size; positivity) hz
  have hr : ‖y‖ = 2 * size y := by unfold size; ring
  unfold zoom
  constructor
  · have h := norm_sub_le (y+size y • z) (size y • z)
    rw [add_sub_cancel_right] at h
    linarith
  · linarith [norm_add_le y (size y • z)]

theorem zoom_eventual {P : R3 → Prop} (h : ∀ᶠ x in infinity, P x) :
    ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1, P (zoom y z) := by
  obtain ⟨R,_,he⟩ := ADM.eventually_iff.mp h
  filter_upwards [ADM.eventually_gt (2*R)] with y hy
  intro z hz
  exact he _ ((show R < size y by unfold size; linarith).trans_le (zoom_annulus y hz).1)

theorem uniform (h : Growth cartesian p u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
      |pull y u z| ≤ C * size y ^ p := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C * (3^p+1),by positivity,?_⟩
  filter_upwards [size_positive,zoom_eventual hb] with y hy hh
  intro z hz
  have ht : |pull y u z| ≤ C * ‖zoom y z‖ ^ p := by
    rw [← Real.norm_eq_abs]
    exact hh z hz
  obtain ⟨hl,hu⟩ := zoom_annulus y hz
  refine ht.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rcases le_total 0 p with hp | hp
  · refine (Real.rpow_le_rpow (norm_nonneg _) hu hp).trans ?_
    rw [Real.mul_rpow (by norm_num) hy.le]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (Real.rpow_le_rpow_of_nonpos hy hl hp).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by linarith [show 0 < (3:ℝ)^p by positivity])

theorem Rate.uniform (h : Rate p u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
      |size y ^ p * pull y u z| ≤ C := by
  obtain ⟨C,hC,hb⟩ := Bernstein.uniform h.growth
  refine ⟨C,hC,?_⟩
  filter_upwards [size_positive,hb] with y hy hh
  intro z hz
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hy _)]
  refine (mul_le_mul_of_nonneg_left (hh z hz) (by positivity : 0 ≤ size y ^ p)).trans ?_
  rw [mul_left_comm,← Real.rpow_add hy,add_neg_cancel,Real.rpow_zero,mul_one]

theorem zoom_smooth (y : R3) : ContDiff ℝ ∞ (zoom y) :=
  contDiff_const.add (contDiff_id.const_smul _)

theorem pull_smooth (h : ContDiffAt ℝ ∞ u (zoom y z)) : ContDiffAt ℝ ∞ (pull y u) z :=
  h.comp _ (zoom_smooth y).contDiffAt

theorem dd_pull (h : DifferentiableAt ℝ u (zoom y z)) (i : Fin 3) :
    dd i (pull y u) z = size y * dd i u (zoom y z) := by
  have h₀ : HasFDerivAt (zoom y) (size y • ContinuousLinearMap.id ℝ R3) z :=
    ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul (size y)).const_add y
  rw [dd,pull,(h.hasFDerivAt.comp z h₀).fderiv]
  simp [dd]

theorem dd2_pull (h : ContDiffAt ℝ ∞ u (zoom y z)) (i j : Fin 3) :
    dd i (dd j (pull y u)) z = size y ^ 2 * dd i (dd j u) (zoom y z) := by
  have he : dd j (pull y u) =ᶠ[𝓝 z] fun z => size y * pull y (dd j u) z := by
    filter_upwards [(zoom_smooth y).continuous.continuousAt.eventually
      (eventually_diff h)] with t ht
    exact dd_pull ht j
  rw [dd_eq he,dd_mul (differentiableAt_const _) (diff (pull_smooth (smooth_dd h j))),
    dd_pull (diff (smooth_dd h j)),dd_const]
  ring

theorem op_pull (h : ContDiffAt ℝ ∞ u (zoom y z)) (a : Coeff) :
    opA (operator y a) (pull y u) z = size y ^ 2 * opA a u (zoom y z) := by
  simp only [opA,operator,dd2_pull h,Finset.mul_sum]
  unfold pull
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem op_eq (h : u =ᶠ[𝓝 x] v) (a : Coeff) : opA a u x = opA a v x := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : dd j u =ᶠ[𝓝 x] dd j v := h.eventuallyEq_nhds.mono fun _ hy => dd_eq hy _
  rw [dd_eq he i]

theorem op_dd_pull (h : ContDiffAt ℝ ∞ u (zoom y z)) (a : Coeff) (i : Fin 3) :
    opA (operator y a) (dd i (pull y u)) z = size y ^ 3 * opA a (dd i u) (zoom y z) := by
  have he : dd i (pull y u) =ᶠ[𝓝 z] fun z => size y * pull y (dd i u) z := by
    filter_upwards [(zoom_smooth y).continuous.continuousAt.eventually
      (eventually_diff h)] with t ht
    exact dd_pull ht i
  rw [op_eq he,op_scale (pull_smooth (smooth_dd h i)),op_pull (smooth_dd h i)]
  ring

/-- A bound in the coordinates of every rescaled ball, relative to an
energy density `E` on that ball. -/
def Bound (p : ℝ) (E : R3 → Scalar) (u : Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
    (size y ^ p * pull y u z)^2 ≤ C * E y z

variable {E : R3 → Scalar}

theorem Bound.term (h : Rate (p-q) u)
    (hv : ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
      (size y ^ q * pull y v z)^2 ≤ E y z) :
    Bound p E (fun x => u x * v x) := by
  obtain ⟨C,hC,hb⟩ := h.uniform
  refine ⟨C^2,sq_nonneg _,?_⟩
  filter_upwards [hb,hv,size_positive] with y hh hg hy
  intro z hz
  have he : size y ^ p * pull y (fun x => u x * v x) z =
      (size y ^ (p-q) * pull y u z) * (size y ^ q * pull y v z) := by
    unfold pull
    simp only [Function.comp_apply]
    rw [mul_mul_mul_comm,← Real.rpow_add hy,sub_add_cancel]
  rw [he,mul_pow]
  exact mul_le_mul (sq_le_sq.mpr ((hh z hz).trans (le_abs_self _))) (hg z hz)
    (sq_nonneg _) (sq_nonneg _)

theorem Bound.add (h : Bound p E u) (g : Bound p E v) :
    Bound p E (fun x => u x + v x) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨D,hD,hd⟩ := g
  refine ⟨2 * (C+D), by positivity, ?_⟩
  filter_upwards [hb,hd] with y h₁ h₂
  intro z hz
  change (size y ^ p * (pull y u z + pull y v z))^2 ≤ _
  rw [mul_add]
  nlinarith only [h₁ z hz,h₂ z hz,
    sq_nonneg (size y ^ p * pull y u z - size y ^ p * pull y v z)]

theorem Bound.congr (h : Bound p E u) (he : u =ᶠ[infinity] v) : Bound p E v := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,zoom_eventual he] with y h₁ h₂
  intro z hz
  change (size y ^ p * v (zoom y z))^2 ≤ _
  rw [← h₂ z hz]
  exact h₁ z hz

theorem Bound.vector [Fintype ι] {g : R3 → Vector ι} (h : ∀ k, Bound p E (f k))
    (hg : ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
      ∀ k, g y k z = size y ^ p * pull y (f k) z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
      energy (g y) z ≤ C * E y z := by
  unfold Bound at h
  choose C hC hb using h
  refine ⟨∑ k, C k,Finset.sum_nonneg fun k _ => hC k,?_⟩
  filter_upwards [eventually_all.mpr hb,hg] with y hh he
  intro z hz
  rw [energy,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [he z hz k]
  exact hh k z hz

variable [Fintype ι]

noncomputable def levels (m : Bool) (f : Vector ι) (y : R3) : Scalar :=
  let g := frame y f
  if m then fun z => energy (jet (jet g)) z + energy (jet g) z + energy g z
  else fun z => energy (jet g) z + energy g z + 0

theorem levels_zero (m : Bool) (f : Vector ι) (y z : R3) :
    energy (frame y f) z ≤ levels m f y z := by
  have h := energy_nonneg (jet (frame y f)) z
  have h' := energy_nonneg (jet (jet (frame y f))) z
  cases m <;> simp only [levels,Bool.false_eq_true,ite_true,ite_false] <;> linarith

theorem levels_first (m : Bool) (f : Vector ι) (y z : R3) :
    energy (jet (frame y f)) z ≤ levels m f y z := by
  have h := energy_nonneg (frame y f) z
  have h' := energy_nonneg (jet (jet (frame y f))) z
  cases m <;> simp only [levels,Bool.false_eq_true,ite_true,ite_false] <;> linarith

theorem levels_second (f : Vector ι) (y z : R3) :
    energy (jet (jet (frame y f))) z ≤ levels true f y z :=
  le_trans (le_add_of_nonneg_right (energy_nonneg _ _))
    (le_add_of_nonneg_right (energy_nonneg _ _))

theorem Linear.bound {m : Bool} (h : Linear m f p u) (hf : Smooth f) :
    Bound p (levels m f) u := by
  induction h with
  | zero => exact ⟨0,le_rfl,Eventually.of_forall fun y z _ => by simp [pull]⟩
  | @val k c h =>
    apply Bound.term (q:=0) (u:=c) (v:=f k) (by simpa using h)
    exact Eventually.of_forall fun y z _ => by
      rw [Real.rpow_zero,one_mul]
      exact (sq_le_energy (frame y f) z k).trans (levels_zero m f y z)
  | @first k i c h =>
    apply Bound.term (q:=1) (u:=c) (v:=dd i (f k)) h
    filter_upwards [zoom_eventual hf] with y hs
    intro z hz
    rw [Real.rpow_one]
    have he : jet (frame y f) (k,i) z = size y * pull y (dd i (f k)) z :=
      dd_pull (Bernstein.diff (hs z hz k)) i
    rw [← he]
    exact (sq_le_energy _ _ _).trans (levels_first m f y z)
  | @second hm k i j c h =>
    subst m
    apply Bound.term (q:=2) (u:=c) (v:=dd i (dd j (f k))) h
    filter_upwards [zoom_eventual hf] with y hs
    intro z hz
    rw [Real.rpow_two]
    have he : jet (jet (frame y f)) ((k,j),i) z = size y^2 * pull y (dd i (dd j (f k))) z :=
      dd2_pull (hs z hz k) i j
    rw [← he]
    exact (sq_le_energy _ _ _).trans (levels_second f y z)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | congr _ he ih => exact ih.congr he

theorem System.residual_bound (h : System a f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
      residual (operator y a) (frame y f) z ≤ K * levels false f y z := by
  apply Bound.vector (f := fun k => opA a (f k))
    (g := fun y k => opA (operator y a) (frame y f k))
    (fun k => (h.equations k).bound h.smooth)
  filter_upwards [zoom_eventual h.smooth] with y hs
  intro z hz k
  rw [Real.rpow_two]
  exact op_pull (hs z hz k) a

theorem System.gradient_residual_bound (h : System a f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
      residual (operator y a) (jet (frame y f)) z ≤ K * levels true f y z := by
  apply Bound.vector (f := fun k => opA a (jet f k))
    (g := fun y k => opA (operator y a) (jet (frame y f) k))
    (fun k => (h.gradient k.1 k.2).bound h.smooth)
  filter_upwards [zoom_eventual h.smooth] with y hs
  intro z hz k
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  exact op_dd_pull (hs z hz k.1) a k.2

theorem energy_bound (hf : ∀ k, Growth cartesian p (f k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in infinity, ∀ z ∈ closedBall (0:R3) 1,
      energy (frame y f) z ≤ C * (size y ^ p)^2 := by
  choose C _ hc using fun k => uniform (hf k)
  refine ⟨∑ k, (C k)^2,Finset.sum_nonneg fun k _ => sq_nonneg _,?_⟩
  filter_upwards [eventually_all.mpr hc] with y hh
  intro z hz
  rw [energy,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow,sq_le_sq]
  exact (hh k z hz).trans (le_abs_self _)

theorem System.scaled_gradient (h : System a f) (hf : ∀ k, Growth cartesian p (f k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in infinity,
      energy (jet (frame y f)) 0 ≤ C * (size y ^ p)^2 := by
  obtain ⟨K,hK,h₁⟩ := h.residual_bound
  obtain ⟨L,hL,h₂⟩ := h.gradient_residual_bound
  obtain ⟨B,hB,hb⟩ := energy_bound hf
  obtain ⟨C,hC,hc⟩ := gradient_bound (ι:=ι) (add_nonneg hK hL)
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  filter_upwards [h₁,h₂,hb,zoom_eventual h.smooth,zoom_eventual h.elliptic]
    with y h₁ h₂ hb hs he
  rw [mul_assoc]
  refine hc (operator y a) (frame y f) _
    (fun z hz k => pull_smooth (hs z hz k))
    (fun z hz => he z (ball_subset_closedBall hz)) ?_ ?_ hb
  · intro z hz
    exact (h₁ z (ball_subset_closedBall hz)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL)
        ((energy_nonneg _ _).trans (levels_zero false f y z)))
  · intro z hz
    exact (h₂ z (ball_subset_closedBall hz)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK)
        ((energy_nonneg _ _).trans (levels_zero true f y z)))

theorem System.growth_gradient (h : System a f) (hf : ∀ k, Growth cartesian p (f k))
    (k : ι × Fin 3) : Growth cartesian (p-1) (jet f k) := by
  obtain ⟨C,hC,hc⟩ := h.scaled_gradient hf
  refine ⟨√C * (1/2 : ℝ)^(p-1),by positivity,?_⟩
  filter_upwards [hc,size_positive,h.smooth] with y hh hy hs
  have h₀ : zoom y 0 = y := by simp [zoom]
  have hd : jet (frame y f) k 0 = size y * jet f k y := by
    have hx : ContDiffAt ℝ ∞ (f k.1) (zoom y 0) := by rw [h₀]; exact hs _
    exact (dd_pull (diff hx) k.2).trans (by rw [h₀];rfl)
  have ht := (sq_le_energy (jet (frame y f)) 0 k).trans hh
  rw [hd] at ht
  have hb : |size y * jet f k y| ≤ √C * size y ^ p := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (√C),Real.sq_sqrt hC]
    exact ht
  rw [abs_mul,abs_of_pos hy] at hb
  change ‖jet f k y‖ ≤ √C * (1/2 : ℝ)^(p-1) * ‖y‖^(p-1)
  rw [Real.norm_eq_abs,mul_assoc,← Real.mul_rpow (by norm_num) (norm_nonneg _),
    show (1/2 : ℝ) * ‖y‖ = size y by unfold size;ring,Real.rpow_sub hy,Real.rpow_one,
    ← mul_div_assoc,le_div_iff₀ hy,mul_comm (|_|)]
  exact hb

theorem estimate_next {n : ℕ} (hs : ∀ᶠ y in infinity, DifferentiableAt ℝ u y)
    (hg : Growth cartesian p u) (hd : ∀ i, Estimate cartesian n (p-1) (dd i u)) :
    Estimate cartesian (n+1) p u := by
  apply Estimate.succ hs hg
  let b := fun (i : Fin 3) (x : R3) => dd i u x • cproj i
  have h (i : Fin 3) : Estimate cartesian n (p-1) (b i) :=
    (hd i).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (cproj i))
  have hb : Estimate cartesian n (p-1) (∑ i, b i) :=
    Finset.sum_induction b (Estimate cartesian n (p-1))
      (fun _ _ h₁ h₂ => h₁.add h₂) (Estimate.zero_fun _ _ _) (fun i _ => h i)
  apply hb.congr
  exact Eventually.of_forall fun x => (Finset.sum_apply x _ _).trans (clm_expand _).symm

/-- The exterior scale-invariant interior estimate. Only a zeroth-order
growth rate for the solution is assumed. -/
theorem System.estimate (h : System a f) (hf : ∀ k, Growth cartesian p (f k))
    (n : ℕ) (k : ι) : Estimate cartesian n p (f k) := by
  induction n generalizing ι p with
  | zero =>
    exact Estimate.zero (h.smooth.mono fun _ hx => (hx k).of_le (by simp)) (hf k)
  | succ n ih =>
    have hg := growth_prolong hf (h.growth_gradient hf)
    refine estimate_next (h.smooth.mono fun _ hx => diff (hx k)) (hf k) ?_
    exact fun i => ih h.prolong hg (Sum.inr (k,i))

end StationaryEnds.Completion.Bernstein
