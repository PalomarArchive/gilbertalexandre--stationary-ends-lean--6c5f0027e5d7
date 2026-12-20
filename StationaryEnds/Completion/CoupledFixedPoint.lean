module

public import StationaryEnds.Completion.CoupledScale

/-!
# A contraction on mixed component norms

The unknowns can occupy different finite or nested Hölder orders. The same
pointwise Cauchy estimate holds simultaneously for every component.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


variable {ι : Type} {s : Scale} {L : ι → ℕ} {δ : ℝ} {U V : Fields ι}

/-- Equality of all components on the open ball. -/
def Agree (U V : Fields ι) : Prop := ∀ i, EqOn (U i) (V i) B

theorem Agree.symm (h : Agree U V) : Agree V U := fun i => (h i).symm

theorem Agree.trans {W : Fields ι} (h : Agree U V) (g : Agree V W) : Agree U W :=
  fun i => (h i).trans (g i)

theorem InBall.congr (hu : InBall s L δ U) (he : Agree V U) : InBall s L δ V :=
  fun i => (hu i).congr (he i)

theorem InBall.eq_limit {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, InBall s L (ε n) (U-V)) : Agree U V := by
  intro i
  have ht := ENNReal.tendsto_ofReal hε
  rw [ENNReal.ofReal_zero] at ht
  exact Scale.eq_of_zero (s := s) (j := L i)
    (le_antisymm (ge_of_tendsto' ht (fun n => (h n i).size)) zero_le)

theorem geometric_decay (a : ℝ) : Tendsto (fun n : ℕ => a * (1/2:ℝ)^n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul a

/-- A contraction estimate in the maximum of possibly different component norms. -/
def Contracts (s : Scale) (L : ι → ℕ) (δ : ℝ) (T : Fields ι → Fields ι) : Prop :=
  ∀ U V, InBall s L δ U → InBall s L δ V → ∀ r : ℝ, 0 ≤ r →
    InBall s L r (U-V) → InBall s L (r/2) (T U - T V)

theorem Contracts.unique {T : Fields ι → Fields ι} (hT : Contracts s L δ T) (hδ : 0 < δ)
    (hU : InBall s L δ U) (hV : InBall s L δ V)
    (hu : Agree (T U) U) (hv : Agree (T V) V) : Agree U V := by
  refine InBall.eq_limit (s := s) (L := L) (geometric_decay (δ+δ)) ?_
  intro n
  induction n with
  | zero => simpa using hU.sub hV
  | succ n ih =>
    have h := hT U V hU hV _ (by positivity) ih
    refine (h.congr (U := T U - T V) (V := U-V) ?_).mono (by ring_nf; exact le_rfl)
    intro i x hx
    exact congrArg₂ (· - ·) (hu i hx).symm (hv i hx).symm

theorem InBall.complete {g : ℕ → Fields ι} (hg : ∀ n, InBall s L δ (g n))
    (hδ : 0 ≤ δ) {ε : ℕ → ℝ} (hε0 : ∀ N, 0 ≤ ε N) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ N k m, N ≤ k → N ≤ m → InBall s L (ε N) (g k - g m)) :
    ∃ U : Fields ι, InBall s L δ U ∧ ∀ n, InBall s L (2 * ε n) (g n - U) := by
  have h (i : ι) := Scale.complete (s := s) (j := L i) (g := fun n => g n i)
    (fun n => (hg n i).regular) hε0 hε
    (fun N k m hk hm => (hc N k m hk hm i).size)
  choose U hreg hlim using h
  have he : ∀ n, InBall s L (2 * ε n) (g n - U) :=
    fun n i => ⟨mul_nonneg zero_le_two (hε0 n), (hg n i).regular.sub (hreg i), hlim i n n le_rfl⟩
  refine ⟨U, fun i => ⟨hδ, hreg i, ?_⟩, he⟩
  have ht := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := δ)).add (hε.const_mul 2))
  rw [mul_zero, add_zero] at ht
  refine ge_of_tendsto' ht (fun n => ?_)
  have hb := (hg n).sub (he n)
  rw [sub_sub_cancel] at hb
  exact (hb i).size

/-- Simultaneous contraction on any family of components and derivative orders.
The Cauchy bound follows by contracting both iterates from their common tail. -/
theorem fixed_point {T : Fields ι → Fields ι} (hδ : 0 < δ)
    (hi : ∀ V, InBall s L δ V → InBall s L δ (T V)) (hc : Contracts s L δ T) :
    ∃ U, InBall s L δ U ∧ Agree (T U) U ∧
      ∀ V, InBall s L δ V → Agree (T V) V → Agree V U := by
  let g : ℕ → Fields ι := fun n => T^[n] 0
  have hs (n : ℕ) : g (n+1) = T (g n) := Function.iterate_succ_apply' T n _
  have hg : ∀ n, InBall s L δ (g n) := by
    intro n
    induction n with
    | zero => exact InBall.zero s L hδ.le
    | succ n ih => rw [hs]; exact hi _ ih
  have hC : ∀ N k m : ℕ, N ≤ k → N ≤ m →
      InBall s L ((δ+δ) * (1/2:ℝ)^N) (g k - g m) := by
    intro N
    induction N with
    | zero =>
      intro k m _ _
      simpa using (hg k).sub (hg m)
    | succ N ih =>
      rintro (_|k) (_|m) hk hm
      all_goals try omega
      rw [hs, hs]
      exact (hc _ _ (hg _) (hg _) _ (by positivity)
        (ih k m (by omega) (by omega))).mono (by ring_nf; exact le_rfl)
  obtain ⟨U,hU,he⟩ := InBall.complete hg hδ.le (fun _ => by positivity)
    (geometric_decay (δ+δ)) hC
  have hfix : Agree (T U) U := by
    refine InBall.eq_limit (s := s) (L := L) (geometric_decay (2*(δ+δ))) ?_
    intro n
    have ha := hc U (g n) hU (hg n) (2 * ((δ+δ)*(1/2:ℝ)^n))
      (by positivity) ((hg n).reverse hU (he n))
    have hb := he (n+1)
    rw [hs] at hb
    have h := ha.add hb
    rw [sub_add_sub_cancel] at h
    exact h.mono (by ring_nf; exact le_rfl)
  exact ⟨U, hU, hfix, fun _ hv he' => hc.unique hδ hv hU he' hfix⟩

end StationaryEnds.Completion.Coupled
