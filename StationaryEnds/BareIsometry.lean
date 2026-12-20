module

public import StationaryEnds.ProductLinks

/-!
# Smooth isometries without a condition on the time field

Both maps act on full product tails. The metric equation is imposed in
one direction only. Invertibility of the Jacobian and the inverse metric
equation follow from the two germ identities.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

structure Bare (l m : Filter Event) (g h : Spacetime) (Φ Ψ : Transform) : Prop where
  sends : Tendsto Φ l m
  returns : Tendsto Ψ m l
  left : Ψ ∘ Φ =ᶠ[l] id
  right : Φ ∘ Ψ =ᶠ[m] id
  smooth : ∀ᶠ p in l, ContDiffAt ℝ ∞ Φ p
  inv : ∀ᶠ p in m, ContDiffAt ℝ ∞ Ψ p
  metric : ∀ᶠ p in l, pullMetric Φ h p = g p

def Future (l : Filter Event) (h : Spacetime) (Φ : Transform) : Prop :=
  ∀ᶠ p in l, fderiv ℝ Φ p vector ⬝ᵥ (h (Φ p) *ᵥ vector) < 0

def Oriented (l : Filter Event) (Φ : Transform) : Prop :=
  ∀ᶠ p in l, 0 < (jacMat Φ p).det

def Time (l : Filter Event) (Φ : Transform) (s : ℝ) : Prop :=
  ∀ᶠ p in l, fderiv ℝ Φ p vector = s • vector

variable {l m n : Filter Event} {g h k : Spacetime} {Φ Ψ Υ Χ : Transform}

theorem Link.bare (T : Link l m g h Φ Ψ) : Bare l m g h Φ Ψ :=
  ⟨T.sends, T.returns, T.left, T.right, T.smooth, T.inv, T.metric⟩

theorem Link.preserves_time (T : Link l m g h Φ Ψ) : Time l Φ 1 := by
  simpa [Time] using T.time

theorem compose_jac {d : ℕ} {A B : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A (B x)) (hB : DifferentiableAt ℝ B x) :
    jacMat (A ∘ B) x = jacMat A (B x) * jacMat B x := by
  ext i j
  change pd j (fun z => A (B z) i) x = _
  rw [pd_comp (f := fun y => A y i) (differentiableAt_pi.mp hA i) hB, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem jac_of_id {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (h : F =ᶠ[𝓝 x] id) : jacMat F x = 1 := by
  ext i j
  change pd j (fun z => F z i) x = _
  have he : (fun z => F z i) =ᶠ[𝓝 x] (fun z => id z i) :=
    h.mono fun _ h => congrFun h i
  rw [pd_congr he]
  change jacMat id x i j = _
  rw [jacMat_apply_eq differentiableAt_id, fderiv_id]
  simp [Matrix.one_apply, Pi.single_apply]

namespace Bare

theorem link (T : Bare l m g h Φ Ψ) (hΦ : Time l Φ 1) : Link l m g h Φ Ψ :=
  ⟨T.sends, T.returns, T.left, T.right, T.smooth, T.inv,
    hΦ.mono fun _ h => h.trans (one_smul ℝ vector), T.metric⟩

theorem diff (T : Bare l m g h Φ Ψ) : ∀ᶠ p in l, DifferentiableAt ℝ Φ p :=
  T.smooth.mono fun _ h => h.differentiableAt (by simp)

theorem diff_inv (T : Bare l m g h Φ Ψ) : ∀ᶠ p in m, DifferentiableAt ℝ Ψ p :=
  T.inv.mono fun _ h => h.differentiableAt (by simp)

theorem compose (T : Bare l m g h Φ Ψ) (U : Bare m n h k Υ Χ) :
    Bare l n g k (Υ ∘ Φ) (Ψ ∘ Χ) := by
  refine ⟨U.sends.comp T.sends, T.returns.comp U.returns, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [T.left, T.sends.eventually U.left] with p hp hq
    exact (congrArg Ψ hq).trans hp
  · filter_upwards [U.right, U.returns.eventually T.right] with p hp hq
    exact (congrArg Υ hq).trans hp
  · filter_upwards [T.smooth, T.sends.eventually U.smooth] with p hp hq
    exact hq.comp p hp
  · filter_upwards [U.inv, U.returns.eventually T.inv] with p hp hq
    exact hq.comp p hp
  · filter_upwards [T.diff, T.sends.eventually U.diff, T.metric, T.sends.eventually U.metric]
      with p hf hu hc hd
    rw [compose_metric k hu hf, ← hc, pullMetric, hd]
    rfl

theorem reverse (T : Bare l m g h Φ Ψ) (hm : Stable m) : Bare m l h g Ψ Φ := by
  refine ⟨T.returns, T.sends, T.right, T.left, T.inv, T.smooth, ?_⟩
  filter_upwards [hm T.right, T.returns.eventually T.diff, T.diff_inv,
    T.returns.eventually T.metric] with p h1 hd hi ht
  have he : Φ ∘ Ψ =ᶠ[𝓝 p] id := h1
  rw [← pull_id h p, ← pull_congr he (hd.comp p hi) h, compose_metric h hd hi]
  rw [pullMetric, ← ht]
  rfl

theorem jacobian (T : Bare l m g h Φ Ψ) (hl : Stable l) :
    ∀ᶠ p in l, jacMat Ψ (Φ p) * jacMat Φ p = 1 := by
  filter_upwards [hl T.left, T.diff, T.sends.eventually T.diff_inv] with p h1 hd hi
  rw [← compose_jac hi hd]
  exact jac_of_id h1

theorem compose_time {s t : ℝ} (T : Bare l m g h Φ Ψ) (U : Bare m n h k Υ Χ)
    (hf : Time l Φ s) (hu : Time m Υ t) : Time l (Υ ∘ Φ) (s*t) := by
  filter_upwards [T.diff, T.sends.eventually U.diff, hf, T.sends.eventually hu] with p hd hi hp hq
  rw [fderiv_comp _ hi hd, ContinuousLinearMap.comp_apply, hp, map_smul, hq, smul_smul]

theorem compose_oriented (T : Bare l m g h Φ Ψ) (U : Bare m n h k Υ Χ)
    (hf : Oriented l Φ) (hu : Oriented m Υ) : Oriented l (Υ ∘ Φ) := by
  filter_upwards [T.diff, T.sends.eventually U.diff, hf, T.sends.eventually hu] with p hd hi hp hq
  rw [compose_jac hi hd, Matrix.det_mul]
  exact mul_pos hq hp

theorem reverse_oriented (T : Bare l m g h Φ Ψ) (hm : Stable m)
    (hf : Oriented l Φ) : Oriented m Ψ := by
  filter_upwards [(T.reverse hm).jacobian hm, T.returns.eventually hf] with p he hp
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact pos_of_mul_pos_right (by rw [h]; norm_num) hp.le

theorem compose_future (T : Bare l m g h Φ Ψ) (U : Link m n h k Υ Χ)
    (hf : Future l h Φ) : Future l k (Υ ∘ Φ) := by
  filter_upwards [T.diff, T.sends.eventually U.diff, T.sends.eventually U.time,
    T.sends.eventually U.metric, hf] with p hd hi hp hq hj
  rw [pairing_pull hi hq, hp] at hj
  rw [fderiv_comp _ hi hd, ContinuousLinearMap.comp_apply]
  exact hj

end Bare

theorem Link.compose_future (T : Link l m g h Φ Ψ) (U : Bare m n h k Υ Χ)
    (hu : Future m k Υ) : Future l k (Υ ∘ Φ) := by
  filter_upwards [T.diff, T.sends.eventually U.diff, T.time, T.sends.eventually hu]
    with p hd hi ht hf
  rw [fderiv_comp _ hi hd, ContinuousLinearMap.comp_apply, ht]
  exact hf

theorem Time.congr {s : ℝ} (ht : Time l Φ s) (hl : Stable l) (he : Φ =ᶠ[l] Υ) :
    Time l Υ s := by
  filter_upwards [ht, hl he] with p hp hq
  rwa [← (show Φ =ᶠ[𝓝 p] Υ from hq).fderiv_eq]

theorem Time.of_conjugate {r : Filter Event} {a b : Spacetime} {P Q R S : Transform} {s : ℝ}
    (T : Bare l m g h Φ Ψ) (U : Link n l a g P Q) (V : Link r m b h R S)
    (hl : Stable l) (hm : Stable m) (hn : Stable n) (hr : Stable r)
    (ht : Time n (S ∘ Φ ∘ P) s) : Time l Φ s := by
  have u := U.reverse hn hl
  have v := V.reverse hr hm
  have W := U.bare.compose (T.compose v.bare)
  have h₁ := W.compose_time V.bare ht V.preserves_time
  have h₂ := u.bare.compose_time (W.compose V.bare) u.preserves_time h₁
  rw [mul_one, one_mul] at h₂
  refine h₂.congr hl ?_
  filter_upwards [U.right, T.sends.eventually V.right] with p hp hq
  change P (Q p) = p at hp
  simp only [Function.comp_apply, hp]
  exact hq

theorem vector_norm (g : Spacetime) (p : Event) : vector ⬝ᵥ (g p *ᵥ vector) = g p 0 0 := by
  simp [vector, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem Link.future (T : Link l m g h Φ Ψ) (ht : ∀ᶠ p in m, h p 0 0 < 0) :
    Future l h Φ := by
  filter_upwards [T.time, T.sends.eventually ht] with p hp hq
  rw [hp, vector_norm]
  exact hq

end

end StationaryEnds.Punctured
