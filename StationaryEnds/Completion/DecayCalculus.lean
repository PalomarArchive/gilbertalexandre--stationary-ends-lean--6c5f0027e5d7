module

public import StationaryEnds.Completion.ExteriorDiffeomorphism

/-!
# Differentiating asymptotic bounds on Cartesian exteriors

A scale records the radius and filter for a family of estimates. The
parameter of a fixed-point problem may range over a bounded open ball in a
Banach space while the Cartesian radius tends to infinity. The power in a
bound drops by one for each Fréchet derivative in the full parameter.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set ADM
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-- A filter at large radius on which eventual assertions hold locally. -/
structure Scale (X : Type) [TopologicalSpace X] where
  tail : Filter X
  radius : X → ℝ
  large : Tendsto radius tail atTop
  localize : ∀ {P : X → Prop}, (∀ᶠ x in tail, P x) → ∀ᶠ x in tail, ∀ᶠ y in 𝓝 x, P y

/-- The physical Cartesian radius. -/
noncomputable def cartesian : Scale E3 where
  tail := infinity
  radius := norm
  large := tendsto_comap
  localize := eventually_local

variable {X Y Z W : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Add a bounded parameter in the open ball of radius two. -/
noncomputable def Scale.joint (S : Scale X) (Y : Type) [NormedAddCommGroup Y] : Scale (X × Y) where
  tail := S.tail ×ˢ 𝓟 (ball 0 2)
  radius := fun z => S.radius z.1
  large := S.large.comp tendsto_fst
  localize := by
    intro P h
    obtain ⟨A, hA, B, hB, he⟩ := mem_prod_iff.mp h
    have ha : ∀ᶠ x in S.tail, x ∈ A := hA
    filter_upwards [tendsto_fst.eventually (S.localize ha), tendsto_snd.eventually
      (show ∀ᶠ y in 𝓟 (ball (0 : Y) 2), y ∈ ball (0 : Y) 2 from mem_principal_self _)]
      with z hz hz'
    filter_upwards [continuous_fst.continuousAt.eventually hz,
      continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hz')] with y hy hy'
    exact he ⟨hy, mem_principal.mp hB hy'⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem Scale.joint_iff {S : Scale X} {P : X × Y → Prop} :
    (∀ᶠ z in (S.joint Y).tail, P z) ↔ ∀ᶠ x in S.tail, ∀ y : Y, ‖y‖ < 2 → P (x, y) := by
  constructor
  · intro h
    obtain ⟨A, hA, B, hB, he⟩ := mem_prod_iff.mp h
    filter_upwards [hA] with x hx
    exact fun y hy => he ⟨hx, mem_principal.mp hB (by simpa [mem_ball] using hy)⟩
  · intro h
    refine mem_prod_iff.mpr ⟨_, h, ball 0 2, mem_principal_self _, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hx y (by simpa [mem_ball] using hy)

omit [NormedSpace ℝ X] in
theorem Scale.large_one (S : Scale X) : ∀ᶠ x in S.tail, 1 ≤ S.radius x :=
  S.large.eventually (eventually_ge_atTop 1)

/-- A zeroth-order rate. -/
def Growth (S : Scale X) (p : ℝ) (f : X → Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in S.tail, ‖f x‖ ≤ C * S.radius x ^ p

/-- `Oₙ(Rᵖ)` in the manuscript, with full Fréchet derivatives. -/
def Estimate (S : Scale X) (n : ℕ) (p : ℝ) {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) : Prop :=
  (∀ᶠ x in S.tail, ContDiffAt ℝ n f x) ∧ Growth S p f ∧
    match n with
    | 0 => True
    | k + 1 => Estimate S k (p - 1) (fderiv ℝ f)
termination_by structural n

variable {S : Scale X} {n : ℕ} {p q : ℝ} {f g : X → Y}

theorem Estimate.smooth (h : Estimate S n p f) : ∀ᶠ x in S.tail, ContDiffAt ℝ n f x := by
  rw [Estimate.eq_def] at h; exact h.1

theorem Estimate.growth (h : Estimate S n p f) : Growth S p f := by
  rw [Estimate.eq_def] at h; exact h.2.1

theorem Estimate.derivative (h : Estimate S (n + 1) p f) :
    Estimate S n (p - 1) (fderiv ℝ f) := by
  rw [Estimate.eq_def] at h; exact h.2.2

theorem Estimate.zero (h : ∀ᶠ x in S.tail, ContDiffAt ℝ 0 f x) (hb : Growth S p f) :
    Estimate S 0 p f := by
  rw [Estimate]; exact ⟨by simpa using h, hb, trivial⟩

theorem Estimate.succ (h : ∀ᶠ x in S.tail, DifferentiableAt ℝ f x)
    (hb : Growth S p f) (hd : Estimate S n (p - 1) (fderiv ℝ f)) :
    Estimate S (n + 1) p f := by
  rw [Estimate]
  refine ⟨?_, hb, hd⟩
  filter_upwards [S.localize h, hd.smooth] with x hx hx'
  rw [Nat.cast_succ]
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fderiv ℝ f, ⟨_, hx, fun y hy => hy.hasFDerivAt⟩, hx'⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem Growth.congr (h : Growth S p f) (he : f =ᶠ[S.tail] g) : Growth S p g := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, he] with x hx he'
  rwa [← he']

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem Growth.weaken (h : Growth S p f) (hp : p ≤ q) : Growth S q f := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, S.large_one] with x hx hr
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hp) hC)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem Growth.tendsToZero (h : Growth S p f) (hp : p < 0) : Tendsto f S.tail (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp S.large).const_mul C

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem Growth.add (hf : Growth S p f) (hg : Growth S p g) :
    Growth S p (fun x => f x + g x) := by
  obtain ⟨C, hC, hb⟩ := hf
  obtain ⟨D, hD, hc⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hb, hc] with x hx hy
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add hx hy)

omit [NormedSpace ℝ X] in
theorem Growth.map (hf : Growth S p f) (L : Y →L[ℝ] Z) : Growth S p (fun x => L (f x)) := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨‖L‖ * C, by positivity, ?_⟩
  filter_upwards [hb] with x hx
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

omit [NormedSpace ℝ X] in
theorem Growth.bilinear {g : X → Z} (hf : Growth S p f) (hg : Growth S q g)
    (L : Y →L[ℝ] Z →L[ℝ] W) : Growth S (p + q) (fun x => L (f x) (g x)) := by
  obtain ⟨C, hC, hb⟩ := hf
  obtain ⟨D, hD, hc⟩ := hg
  refine ⟨‖L‖ * C * D, by positivity, ?_⟩
  filter_upwards [hb, hc, S.large_one] with x hx hy hr
  have hpos : 0 < S.radius x := zero_lt_one.trans_le hr
  rw [Real.rpow_add hpos]
  calc
    _ ≤ ‖L‖ * ‖f x‖ * ‖g x‖ := L.le_opNorm₂ _ _
    _ ≤ ‖L‖ * (C * S.radius x ^ p) * (D * S.radius x ^ q) := by gcongr
    _ = _ := by ring

namespace Estimate

theorem congr (h : Estimate S n p f) (he : f =ᶠ[S.tail] g) : Estimate S n p g := by
  induction n generalizing Y p with
  | zero =>
    apply Estimate.zero _ (h.growth.congr he)
    filter_upwards [h.smooth, S.localize he] with x hx he'
    exact hx.congr_of_eventuallyEq (EventuallyEq.symm he')
  | succ n ih =>
    have hd : fderiv ℝ f =ᶠ[S.tail] fderiv ℝ g :=
      (S.localize he).mono fun _ h' => EventuallyEq.fderiv_eq h'
    refine Estimate.succ ?_ (h.growth.congr he) (ih h.derivative hd)
    filter_upwards [h.smooth, S.localize he] with x hx he'
    exact (hx.differentiableAt (by simp)).congr_of_eventuallyEq (EventuallyEq.symm he')

theorem weaken (h : Estimate S n p f) (hp : p ≤ q) : Estimate S n q f := by
  induction n generalizing Y p q with
  | zero => exact Estimate.zero (by simpa using h.smooth) (h.growth.weaken hp)
  | succ n ih =>
    rw [Estimate]
    exact ⟨h.smooth, h.growth.weaken hp, ih h.derivative (by linarith)⟩

theorem lower (h : Estimate S (n + 1) p f) : Estimate S n p f := by
  induction n generalizing Y p with
  | zero =>
    exact Estimate.zero (h.smooth.mono fun _ hx => hx.of_le (by norm_num)) h.growth
  | succ n ih =>
    rw [Estimate]
    exact ⟨h.smooth.mono fun _ hx => hx.of_le (by simp), h.growth, ih h.derivative⟩

theorem of_le {m : ℕ} (h : Estimate S n p f) (hm : m ≤ n) : Estimate S m p f := by
  induction n with
  | zero => rwa [show m = 0 by omega]
  | succ n ih =>
    rcases eq_or_lt_of_le hm with rfl | he
    · exact h
    exact ih h.lower (by omega)

theorem zero_fun (S : Scale X) (n : ℕ) (p : ℝ) :
    Estimate S n p (fun _ => (0 : Y)) := by
  induction n generalizing Y p with
  | zero =>
    exact Estimate.zero (Eventually.of_forall fun _ => contDiffAt_const)
      ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    rw [Estimate]
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const, ⟨0, le_rfl, by simp⟩, ?_⟩
    change Estimate S n (p - 1) (fderiv ℝ (Function.const X (0 : Y)))
    rw [fderiv_const]
    exact ih (p - 1)

theorem const (S : Scale X) (n : ℕ) (v : Y) : Estimate S n 0 (fun _ => v) := by
  have hb : Growth S 0 (fun _ => v) := ⟨‖v‖, norm_nonneg _, by simp⟩
  cases n with
  | zero => exact Estimate.zero (Eventually.of_forall fun _ => contDiffAt_const) hb
  | succ n =>
    rw [Estimate]
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const, hb, ?_⟩
    change Estimate S n (0 - 1) (fderiv ℝ (Function.const X v))
    rw [fderiv_const]
    exact zero_fun S n _

theorem linear (L : X →L[ℝ] Y) (hb : Growth S 1 L) (n : ℕ) : Estimate S n 1 L := by
  cases n with
  | zero => exact Estimate.zero (Eventually.of_forall fun _ => L.contDiff.contDiffAt) hb
  | succ n =>
    rw [Estimate]
    refine ⟨Eventually.of_forall fun _ => L.contDiff.contDiffAt, hb, ?_⟩
    change Estimate S n (1 - 1) (fderiv ℝ L)
    rw [sub_self]
    exact (Estimate.const S n L).congr (Eventually.of_forall fun x => L.hasFDerivAt.fderiv.symm)

theorem add (hf : Estimate S n p f) (hg : Estimate S n p g) :
    Estimate S n p (fun x => f x + g x) := by
  induction n generalizing Y p with
  | zero =>
    exact Estimate.zero (by filter_upwards [hf.smooth, hg.smooth] with x h₁ h₂; exact h₁.add h₂)
      (hf.growth.add hg.growth)
  | succ n ih =>
    rw [Estimate]
    refine ⟨?_, hf.growth.add hg.growth, (ih hf.derivative hg.derivative).congr ?_⟩
    · filter_upwards [hf.smooth, hg.smooth] with x h₁ h₂
      exact h₁.add h₂
    · filter_upwards [hf.smooth, hg.smooth] with x h₁ h₂
      exact ((h₁.differentiableAt (by simp)).hasFDerivAt.add
        (h₂.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem map (hf : Estimate S n p f) (L : Y →L[ℝ] Z) :
    Estimate S n p (fun x => L (f x)) := by
  induction n generalizing Y Z p with
  | zero =>
    exact Estimate.zero (hf.smooth.mono fun x hx => L.contDiff.contDiffAt.comp x hx)
      (hf.growth.map L)
  | succ n ih =>
    rw [Estimate]
    refine ⟨hf.smooth.mono fun x hx => L.contDiff.contDiffAt.comp x hx,
      hf.growth.map L, (ih hf.derivative (L.postcomp X)).congr ?_⟩
    filter_upwards [hf.smooth] with x hx
    exact (L.hasFDerivAt.comp x (hx.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem neg (hf : Estimate S n p f) : Estimate S n p (fun x => -f x) :=
  hf.map (-ContinuousLinearMap.id ℝ Y)

theorem sub (hf : Estimate S n p f) (hg : Estimate S n p g) :
    Estimate S n p (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem bilinear {g : X → Z} (hf : Estimate S n p f) (hg : Estimate S n q g)
    (L : Y →L[ℝ] Z →L[ℝ] W) :
    Estimate S n (p + q) (fun x => L (f x) (g x)) := by
  induction n generalizing Y Z W p q with
  | zero =>
    refine Estimate.zero ?_ (hf.growth.bilinear hg.growth L)
    filter_upwards [hf.smooth, hg.smooth] with x h₁ h₂
    exact (L.contDiff.contDiffAt.comp x h₁).clm_apply h₂
  | succ n ih =>
    let M := ContinuousLinearMap.compL ℝ X Z W
    let N := ContinuousLinearMap.compL ℝ X Y W
    have hu := ih (hf.lower.map L) hg.derivative M
    have hv := ih (hg.lower.map L.flip) hf.derivative N
    rw [show q + (p - 1) = p + (q - 1) by ring] at hv
    rw [Estimate]
    refine ⟨?_, hf.growth.bilinear hg.growth L, ?_⟩
    · filter_upwards [hf.smooth, hg.smooth] with x h₁ h₂
      exact (L.contDiff.contDiffAt.comp x h₁).clm_apply h₂
    · rw [show p + q - 1 = p + (q - 1) by ring]
      apply (hu.add hv).congr
      filter_upwards [hf.smooth, hg.smooth] with x h₁ h₂
      have hd := (L.hasFDerivAt.comp x (h₁.differentiableAt (by simp)).hasFDerivAt).clm_apply
        (h₂.differentiableAt (by simp)).hasFDerivAt
      exact hd.fderiv.symm

theorem clm_apply {a : X → Y →L[ℝ] Z} (ha : Estimate S n p a) (hf : Estimate S n q f) :
    Estimate S n (p + q) (fun x => a x (f x)) :=
  ha.bilinear hf (ContinuousLinearMap.id ℝ _)

theorem clm_comp {a : X → Z →L[ℝ] W} {b : X → Y →L[ℝ] Z}
    (ha : Estimate S n p a) (hb : Estimate S n q b) :
    Estimate S n (p + q) (fun x => a x ∘L b x) :=
  ha.bilinear hb (ContinuousLinearMap.compL ℝ Y Z W)

theorem prodMk {g : X → Z} (hf : Estimate S n p f) (hg : Estimate S n p g) :
    Estimate S n p (fun x => (f x, g x)) := by
  have h := (hf.map (ContinuousLinearMap.inl ℝ Y Z)).add (hg.map (ContinuousLinearMap.inr ℝ Y Z))
  simpa using h

theorem comp {T : Scale Y} {a : Y → Z} (ha : Estimate T n p a) (hf : Estimate S n 1 f)
    (hp : p ≤ 0) (ht : Tendsto f S.tail T.tail)
    (hr : ∀ᶠ x in S.tail, S.radius x / 2 ≤ T.radius (f x)) :
    Estimate S n p (a ∘ f) := by
  induction n generalizing Z p
  all_goals
    have hs := (hf.smooth.and (ht.eventually ha.smooth)).mono
      fun x hx => hx.2.comp x hx.1
    have hb : Growth S p (a ∘ f) := by
      obtain ⟨C, hC, h⟩ := ha.growth
      refine ⟨C / 2 ^ p, by positivity, ?_⟩
      filter_upwards [ht.eventually h, hr, S.large_one] with x hx hxr hx1
      have hr' : 0 < S.radius x := zero_lt_one.trans_le hx1
      apply hx.trans
      calc
        _ ≤ C * (S.radius x / 2) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hxr hp) hC
        _ = _ := by rw [Real.div_rpow hr'.le (by norm_num)]; ring
    rw [Estimate]
    refine ⟨hs, hb, ?_⟩
  case zero => trivial
  case succ n ih _ _ =>
      have hd := ih ha.derivative hf.lower (by linarith)
      have hd' := hd.clm_comp hf.derivative
      rw [sub_self, add_zero] at hd'
      apply hd'.congr
      filter_upwards [hf.smooth, ht.eventually ha.smooth] with x h₁ h₂
      exact (fderiv_comp x (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))).symm

theorem cartesian_id (n : ℕ) : Estimate cartesian n 1 (fun x => x) :=
  Estimate.linear (ContinuousLinearMap.id ℝ E3)
    ⟨1, zero_le_one, Eventually.of_forall fun x => by simp [cartesian]⟩ n

theorem tendsToZero (h : Estimate S n p f) (hp : p < 0) : Tendsto f S.tail (𝓝 0) :=
  h.growth.tendsToZero hp

theorem iterated (h : Estimate S n p f) {j : ℕ} (hj : j ≤ n) :
    Growth S (p - j) (iteratedFDeriv ℝ j f) := by
  induction j generalizing n Y p with
  | zero => simpa only [Growth, Nat.cast_zero, sub_zero, norm_iteratedFDeriv_zero] using h.growth
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hd := ih h.derivative (Nat.le_of_succ_le_succ hj)
      rw [Nat.cast_succ, show p - (j + 1 : ℝ) = p - 1 - j by ring]
      simpa only [Growth, norm_iteratedFDeriv_fderiv] using hd

theorem of_iterated (hs : ∀ᶠ x in S.tail, ContDiffAt ℝ n f x)
    (h : ∀ j ≤ n, Growth S (p - j) (iteratedFDeriv ℝ j f)) : Estimate S n p f := by
  induction n generalizing Y p
  all_goals
    have hb : Growth S p f := by
      simpa only [Growth, Nat.cast_zero, sub_zero, norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _)
    rw [Estimate]
    refine ⟨hs, hb, ?_⟩
  case zero => trivial
  case succ n ih _ _ =>
    refine ih (hs.mono fun _ hx => hx.fderiv_right (by simp)) ?_
    intro j hj
    rw [show p - 1 - j = p - ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    simpa only [Growth, norm_iteratedFDeriv_fderiv] using h (j + 1) (Nat.succ_le_succ hj)

/-- Differentiating inversion preserves order zero when the inverses
stay uniformly bounded. -/
theorem ring_inverse {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {a : X → R} (ha : Estimate S n 0 a) (hu : ∀ᶠ x in S.tail, IsUnit (a x))
    (hb : Growth S 0 (fun x => Ring.inverse (a x))) :
    Estimate S n 0 (fun x => Ring.inverse (a x)) := by
  induction n with
  | zero =>
    apply Estimate.zero _ hb
    filter_upwards [ha.smooth, hu] with x hx hu'
    obtain ⟨u, hu⟩ := hu'
    have h : ContDiffAt ℝ 0 Ring.inverse (a x) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact h.comp x hx
  | succ n ih =>
    have hi := ih ha.lower
    have hd := (hi.bilinear hi (ContinuousLinearMap.mulLeftRight ℝ R)).neg.clm_comp ha.derivative
    rw [add_zero, zero_add] at hd
    refine Estimate.succ ?_ hb (hd.congr ?_)
    · filter_upwards [ha.smooth, hu] with x hx hu'
      exact (differentiableAt_inverse hu').comp x (hx.differentiableAt (by simp))
    · filter_upwards [ha.smooth, hu] with x hx hu'
      obtain ⟨u, hu⟩ := hu'
      have h : HasFDerivAt Ring.inverse
          (-(ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (a x)) (Ring.inverse (a x))))
          (a x) := by
        rw [← hu, Ring.inverse_unit]
        exact hasFDerivAt_ringInverse u
      exact (h.comp x (hx.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

end Estimate

end StationaryEnds.Completion
