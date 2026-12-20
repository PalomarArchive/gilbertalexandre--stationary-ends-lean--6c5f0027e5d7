module

public import StationaryEnds.Completion.BernsteinGradient
public import StationaryEnds.Completion.ConstructedEntry

/-!
# Prolongation of scale-invariant exterior systems

The finite collection of linear expressions with their coefficient
rates is closed under differentiation. We keep the original potentials
in the prolonged system with one factor of inverse radius so that every
entry has the weight of a first derivative.
-/

@[expose] public section

namespace StationaryEnds.Completion.Bernstein

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open scoped ContDiff


open ADM (infinity)

/-- Coefficients of order `p` and their differentiated estimates. -/
def Rate (p : ℝ) (c : Scalar) : Prop :=
  ∀ n, Estimate cartesian n (-p) c

variable {c d u v : Scalar} {p q : ℝ}

theorem Rate.growth (h : Rate p c) : Growth cartesian (-p) c := (h 0).growth

theorem Rate.diff (h : Rate p c) : ∀ᶠ x in infinity, DifferentiableAt ℝ c x :=
  (h 1).smooth.mono fun _ hx => hx.differentiableAt (by simp)

theorem Rate.congr (h : Rate p c) (he : c =ᶠ[infinity] d) : Rate p d :=
  fun n => (h n).congr he

theorem Rate.add (h : Rate p c) (g : Rate p d) : Rate p (fun x => c x + d x) :=
  fun n => (h n).add (g n)

theorem Rate.sub (h : Rate p c) (g : Rate p d) : Rate p (fun x => c x - d x) :=
  fun n => (h n).sub (g n)

theorem Rate.neg (h : Rate p c) : Rate p (fun x => -c x) := fun n => (h n).neg

theorem Rate.const (z : ℝ) : Rate 0 (fun _ => z) := by
  intro n
  rw [neg_zero]
  exact Estimate.const cartesian _ _

theorem Rate.mul (h : Rate p c) (g : Rate q d) :
    Rate (p+q) (fun x => c x * d x) := by
  intro n
  rw [neg_add]
  exact (h n).bilinear (g n) (ContinuousLinearMap.mul ℝ ℝ)

theorem Rate.scale (h : Rate p c) (z : ℝ) : Rate p (fun x => z * c x) := by
  simpa using (Rate.const z).mul h

theorem Rate.der (h : Rate p c) (i : Fin 3) : Rate (p+1) (dd i c) := by
  intro n
  rw [show -(p+1) = -p-1 by ring]
  exact (h (n+1)).derivative.map (ContinuousLinearMap.apply ℝ ℝ (ev i))

theorem Rate.sum {ι : Type} [Fintype ι] {g : Vector ι} (h : ∀ k, Rate p (g k)) :
    Rate p (fun x => ∑ k, g k x) := by
  have hs : Rate p (∑ k, g k) := Finset.sum_induction g (Rate p)
    (fun _ _ h₁ h₂ => h₁.add h₂) (fun n => Estimate.zero_fun _ _ _) (fun k _ => h k)
  exact hs.congr (Eventually.of_forall fun x => Finset.sum_apply x _ _)

/-- The weight `1/R` gives every entry of the prolonged system the
same decay as one derivative of the original field. -/
noncomputable def invRadius (x : R3) : ℝ := 1 / ‖x‖

theorem invRadius_smooth : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ invRadius x :=
  (ADM.scaled_coulomb 1).smooth

theorem invRadius_rate : Rate 1 invRadius := by
  intro n
  unfold invRadius
  simpa only [Nat.cast_one] using
    Coupled.Ernst.scaled_estimate (ADM.scaled_coulomb 1) n

theorem exterior_positive : ∀ᶠ x in infinity, 0 < ‖x‖ :=
  cartesian.large.eventually (eventually_gt_atTop 0)

theorem radius_rate : Rate (-1) (fun x => ‖x‖) := by
  have hr : Rate (-2) (fun x => ‖x‖^2) := by
    intro n
    have h := (Estimate.cartesian_id n).bilinear (Estimate.cartesian_id n) (innerSL ℝ)
    norm_num at h ⊢
    exact h.congr (Eventually.of_forall fun x => real_inner_self_eq_norm_sq x)
  have h := hr.mul invRadius_rate
  norm_num at h
  apply h.congr
  filter_upwards [exterior_positive] with x hx
  unfold invRadius
  field_simp

variable {ι : Type} {f : Vector ι} {a : Coeff} {m : Bool}

/-- A linear expression in the field and its derivatives with homogeneous
coefficient estimates. The flag allows second derivatives in the equations
obtained by commuting a coordinate derivative past the principal part. -/
inductive Linear (m : Bool) (f : Vector ι) (p : ℝ) : Scalar → Prop
  | zero : Linear m f p (fun _ => 0)
  | val (k : ι) {c : Scalar} (h : Rate p c) : Linear m f p (fun x => c x * f k x)
  | first (k : ι) (i : Fin 3) {c : Scalar} (h : Rate (p-1) c) :
      Linear m f p (fun x => c x * dd i (f k) x)
  | second (hm : m = true) (k : ι) (i j : Fin 3) {c : Scalar} (h : Rate (p-2) c) :
      Linear m f p (fun x => c x * dd i (dd j (f k)) x)
  | add {u v : Scalar} (hu : Linear m f p u) (hv : Linear m f p v) :
      Linear m f p (fun x => u x + v x)
  | congr {u v : Scalar} (hu : Linear m f p u) (he : u =ᶠ[infinity] v) : Linear m f p v

theorem Linear.sum {κ : Type} [Fintype κ] {g : Vector κ}
    (h : ∀ k, Linear m f p (g k)) : Linear m f p (fun x => ∑ k, g k x) := by
  have hs : Linear m f p (∑ k, g k) := Finset.sum_induction g (Linear m f p)
    (fun _ _ h₁ h₂ => h₁.add h₂) .zero (fun k _ => h k)
  exact hs.congr (Eventually.of_forall fun x => Finset.sum_apply x _ _)

def Smooth (f : Vector ι) : Prop :=
  ∀ᶠ x in infinity, ∀ k, ContDiffAt ℝ ∞ (f k) x

theorem Linear.diff (h : Linear false f p u) (hf : Smooth f) :
    ∀ᶠ x in infinity, DifferentiableAt ℝ u x := by
  induction h with
  | zero => exact Eventually.of_forall fun _ => differentiableAt_const _
  | val k h =>
    filter_upwards [hf,h.diff] with x hs hc
    exact hc.mul (Bernstein.diff (hs k))
  | first k i h =>
    filter_upwards [hf,h.diff] with x hs hc
    exact hc.mul (Bernstein.diff (smooth_dd (hs k) i))
  | second hm => contradiction
  | add _ _ hu hv =>
    filter_upwards [hu,hv] with x hs ht
    exact hs.add ht
  | congr _ he ih =>
    filter_upwards [ADM.eventually_local he,ih] with x hx hh
    exact hh.congr_of_eventuallyEq (EventuallyEq.symm hx)

theorem Linear.der (h : Linear false f p u) (hf : Smooth f) (i : Fin 3) :
    Linear true f (p+1) (dd i u) := by
  induction h with
  | zero => rw [dd_const]; exact .zero
  | @val k c h =>
    have h₁ : Rate (p+1-1) c := by simpa using h
    apply ((Linear.first k i h₁).add (.val k (h.der i))).congr
    filter_upwards [hf,h.diff] with x hs hc
    exact (dd_mul hc (Bernstein.diff (hs k)) i).symm
  | @first k j c h =>
    have h₁ : Rate (p+1-2) c := by rwa [show p+1-2 = p-1 by ring]
    have h₂ : Rate (p+1-1) (dd i c) := by
      rw [show p+1-1 = p-1+1 by ring]
      exact h.der i
    apply ((Linear.second rfl k i j h₁).add (.first k j h₂)).congr
    filter_upwards [hf,h.diff] with x hs hc
    exact (dd_mul hc (Bernstein.diff (smooth_dd (hs k) j)) i).symm
  | second hm => contradiction
  | add h g hu hv =>
    apply (hu.add hv).congr
    filter_upwards [h.diff hf,g.diff hf] with x hs ht
    exact (dd_add hs ht i).symm
  | congr _ he ih =>
    apply ih.congr
    filter_upwards [ADM.eventually_local he] with x hx
    exact dd_eq hx i

theorem Linear.times (h : Linear false f p u) (hd : Rate q d) :
    Linear true f (q+p) (fun x => d x * u x) := by
  induction h with
  | zero => exact Linear.zero.congr (Eventually.of_forall fun _ => (mul_zero _).symm)
  | val k h =>
    exact (Linear.val k (hd.mul h)).congr (Eventually.of_forall fun _ => mul_assoc _ _ _)
  | @first k i c h =>
    have hh : Rate (q+p-1) (fun x => d x * c x) := by
      rw [show q+p-1 = q+(p-1) by ring]; exact hd.mul h
    exact (Linear.first k i hh).congr (Eventually.of_forall fun _ => mul_assoc _ _ _)
  | second hm => contradiction
  | add _ _ hu hv =>
    exact (hu.add hv).congr (Eventually.of_forall fun _ => (mul_add _ _ _).symm)
  | congr _ he ih =>
    exact ih.congr (he.mono fun _ hh => congrArg (_ * ·) hh)

/-- Prolong the field by its first derivatives, retaining the original
entries with a reciprocal radial weight. -/
noncomputable def prolong (f : Vector ι) : Vector (ι ⊕ ι × Fin 3) :=
  Sum.elim (fun k x => invRadius x * f k x) (jet f)

theorem Smooth.prolong (h : Smooth f) : Smooth (Bernstein.prolong f) := by
  filter_upwards [h,invRadius_smooth] with x hs hh
  exact Sum.rec (fun k => hh.mul (hs k)) (fun k => jet_smooth hs k)

theorem Linear.prolong (h : Linear true f (p+1) u) :
    Linear false (Bernstein.prolong f) p u := by
  induction h with
  | zero => exact .zero
  | @val k c h =>
    have hh : Rate p (fun x => c x * ‖x‖) := by simpa using h.mul radius_rate
    apply (Linear.val (Sum.inl k) hh).congr
    filter_upwards [exterior_positive] with x hx
    change c x * ‖x‖ * (1 / ‖x‖ * f k x) = c x * f k x
    field_simp
  | @first k i c h =>
    exact Linear.val (Sum.inr (k,i)) (show Rate p c by simpa using h)
  | @second _ k i j c h =>
    have hh : Rate (p-1) c := by rwa [show p-1 = p+1-2 by ring]
    exact Linear.first (Sum.inr (k,j)) i hh
  | add _ _ hu hv => exact hu.add hv
  | congr _ he ih => exact ih.congr he

theorem dd_comm_third {x : R3} (hu : ContDiffAt ℝ ∞ u x) (i j k : Fin 3) :
    dd i (dd j (dd k u)) x = dd j (dd k (dd i u)) x := by
  rw [dd_comm ((smooth_dd hu k).of_le (by simp)) i j]
  apply dd_eq
  filter_upwards [(hu.of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)]
    with y hy
  exact dd_comm hy i k

theorem dd_op {x : R3} (ha : ∀ j k, DifferentiableAt ℝ (a j k) x)
    (hu : ContDiffAt ℝ ∞ u x) (i : Fin 3) :
    dd i (opA a u) x = opA a (dd i u) x +
      ∑ j, ∑ k, dd i (a j k) x * dd j (dd k u) x := by
  have hd (j k : Fin 3) := (ha j k).fun_mul (diff (smooth_dd (smooth_dd hu k) j))
  unfold opA
  rw [dd_sum (f := fun j y => ∑ k, a j k y * dd j (dd k u) y)
    (fun j => DifferentiableAt.fun_sum (fun k _ => hd j k)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dd_sum (f := fun k y => a j k y * dd j (dd k u) y) (hd j),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dd_mul (ha j k) (diff (smooth_dd (smooth_dd hu k) j)),dd_comm_third hu i j k]

/-- A homogeneous second-order elliptic system at infinity. -/
structure System (a : Coeff) (f : Vector ι) : Prop where
  elliptic : ∀ᶠ x in infinity, Near a x
  principal : ∀ i j, Rate 0 (a i j)
  smooth : Smooth f
  equations : ∀ k, Linear false f 2 (opA a (f k))

theorem System.gradient (h : System a f) (k : ι) (i : Fin 3) :
    Linear true f 3 (opA a (dd i (f k))) := by
  have h₁ : Linear true f 3 (dd i (opA a (f k))) := by
    rw [show (3:ℝ) = 2+1 by norm_num]
    exact (h.equations k).der h.smooth i
  have h₂ : Linear true f 3 (fun x => ∑ j, ∑ l,
      -dd i (a j l) x * dd j (dd l (f k)) x) := by
    apply Linear.sum
    intro j
    apply Linear.sum
    intro l
    apply Linear.second rfl k j l
    norm_num
    simpa using ((h.principal j l).der i).neg
  apply (h₁.add h₂).congr
  filter_upwards [h.smooth,eventually_all.mpr fun j => eventually_all.mpr fun l =>
    (h.principal j l).diff] with x hs ha
  simp only [dd_op ha (hs k),neg_mul,Finset.sum_neg_distrib,add_neg_cancel_right]

theorem System.weighted (h : System a f) (k : ι) :
    Linear true f 3 (opA a (fun y => invRadius y * f k y)) := by
  have h₁ : Linear true f 3 (fun y => invRadius y * opA a (f k) y) := by
    rw [show (3:ℝ) = 1+2 by norm_num]
    exact (h.equations k).times invRadius_rate
  have h₂ : Rate 3 (opA a invRadius) := by
    unfold opA
    apply Rate.sum
    intro i
    apply Rate.sum
    intro j
    have hr := (h.principal i j).mul ((invRadius_rate.der j).der i)
    norm_num at hr
    exact hr
  have h₃ : Linear true f 3 (fun y => ∑ i, ∑ j, a i j y *
      (dd i invRadius y * dd j (f k) y + dd j invRadius y * dd i (f k) y)) := by
    apply Linear.sum
    intro i
    apply Linear.sum
    intro j
    have hr (l : Fin 3) : Rate (3-1) (fun y => a i j y * dd l invRadius y) := by
      have hg := (h.principal i j).mul (invRadius_rate.der l)
      norm_num at hg ⊢
      exact hg
    apply ((Linear.first k j (hr i)).add (.first k i (hr j))).congr
    exact Eventually.of_forall fun _ => by ring
  apply ((h₁.add (.val k h₂)).add h₃).congr
  filter_upwards [h.smooth,invRadius_smooth] with x hs hw
  exact (op_mul hw (hs k) a).symm

theorem System.prolong (h : System a f) : System a (Bernstein.prolong f) := by
  refine ⟨h.elliptic,h.principal,h.smooth.prolong,?_⟩
  rintro (k | ⟨k,i⟩)
  · apply Linear.prolong
    rw [show (2:ℝ)+1 = 3 by norm_num]
    exact h.weighted k
  · apply Linear.prolong
    rw [show (2:ℝ)+1 = 3 by norm_num]
    exact h.gradient k i

theorem growth_prolong (hf : ∀ k, Growth cartesian p (f k))
    (hd : ∀ k, Growth cartesian (p-1) (jet f k)) :
    ∀ k, Growth cartesian (p-1) (prolong f k) := by
  rintro (k | k)
  · rw [show p-1 = -1+p by ring]
    exact invRadius_rate.growth.bilinear (hf k) (ContinuousLinearMap.mul ℝ ℝ)
  · exact hd k

end StationaryEnds.Completion.Bernstein
