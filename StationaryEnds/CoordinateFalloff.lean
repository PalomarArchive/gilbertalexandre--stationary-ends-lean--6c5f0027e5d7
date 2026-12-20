module

public import StationaryEnds.ProductProjection
public import StationaryEnds.VacuumEnd.InvariantDecay

/-!
# Uniform coordinate estimates on the full product tail

The inverse-radius profiles of the stationary data control derivatives
with respect to all four coordinates. In particular the Christoffel symbols
are quadratic in inverse radius and their derivatives decay one order faster.
The same constants work at every time.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Matrix SectionChange
open scoped ContDiff

/-- Coordinate falloff used in radial Killing transport. -/
structure CoordinateFalloff (g : Spacetime) : Prop where
  smooth : ∀ᶠ p in atEnd, MetricC3 g (fun z => (g z)⁻¹) p
  stationary : ∀ᶠ p in atEnd, ∀ i j, pd 0 (fun z => g z i j) p = 0
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atEnd,
    (∀ i j, |g p i j - eta4 i j| ≤ C / eucR (spat p)) ∧
    (∀ i j k, |pd i (fun z => g z j k) p| ≤ C / eucR (spat p) ^ 2) ∧
    (∀ i j k, |christoffel g (fun z => (g z)⁻¹) i j k p| ≤ C / eucR (spat p) ^ 2) ∧
    ∀ i j k l, |pd i (christoffel g (fun z => (g z)⁻¹) j k l) p| ≤ C / eucR (spat p) ^ 3

theorem atEnd_eventually_nhds {P : Event → Prop} (h : ∀ᶠ p in atEnd, P p) :
    ∀ᶠ p in atEnd, ∀ᶠ q in 𝓝 p, P q := by
  obtain ⟨R, hR, he⟩ := eventually_tail.mp h
  exact eventually_tail.mpr ⟨R, hR, fun _ hp => ((tail_open R).eventually_mem hp).mono he⟩

theorem atEnd_space : Tendsto space atEnd ADM.infinity := tendsto_comap

/-- A scalar coefficient on spacetime obtained from a rescaled spatial profile. -/
def EndScaled (k : ℕ) (f : Event → ℝ) : Prop :=
  ∃ F : E3 → ℝ, ADM.Scaled k F ∧ f =ᶠ[atEnd] fun p => F (space p)

namespace EndScaled

variable {k m : ℕ} {f g : Event → ℝ}

theorem smooth (hf : EndScaled k f) : ∀ᶠ p in atEnd, ContDiffAt ℝ ∞ f p := by
  obtain ⟨F, hs, he⟩ := hf
  filter_upwards [atEnd_eventually_nhds he, atEnd_space.eventually hs.smooth] with p hp hF
  exact (hF.comp p space.contDiff.contDiffAt).congr_of_eventuallyEq hp

theorem stationary (hf : EndScaled k f) : ∀ᶠ p in atEnd, pd 0 f p = 0 := by
  obtain ⟨F, hs, he⟩ := hf
  filter_upwards [atEnd_eventually_nhds he, atEnd_space.eventually hs.smooth] with p hp hF
  rw [pd_congr hp, pd_of_hasFDerivAt (f := fun q => F (space q))
    ((hF.differentiableAt (by simp)).hasFDerivAt.comp p space.hasFDerivAt),
    ContinuousLinearMap.comp_apply, show space (Pi.single 0 1) = 0 from space_zero, map_zero]

theorem derivative (hf : EndScaled k f) (i : Fin 4) : EndScaled (k+1) (pd i f) := by
  cases i using Fin.cases with
  | zero =>
    exact ⟨fun _ => 0, ⟨1, fun _ => 0, one_pos, contDiffOn_const, fun _ _ _ _ => by simp⟩,
      hf.stationary⟩
  | succ j =>
    obtain ⟨F, hs, he⟩ := hf
    refine ⟨_, hs.partial j, ?_⟩
    filter_upwards [atEnd_eventually_nhds he, atEnd_space.eventually hs.smooth] with p hp hF
    rw [pd_congr hp, pd_of_hasFDerivAt (f := fun q => F (space q))
      ((hF.differentiableAt (by simp)).hasFDerivAt.comp p space.hasFDerivAt),
      ContinuousLinearMap.comp_apply, space_succ]
    rfl

theorem add (hf : EndScaled k f) (hg : EndScaled k g) : EndScaled k (fun p => f p + g p) := by
  obtain ⟨F, hs, he⟩ := hf
  obtain ⟨G, ht, hd⟩ := hg
  exact ⟨_, hs.add ht, he.add hd⟩

theorem sub (hf : EndScaled k f) (hg : EndScaled k g) : EndScaled k (fun p => f p - g p) := by
  obtain ⟨F, hs, he⟩ := hf
  obtain ⟨G, ht, hd⟩ := hg
  exact ⟨_, hs.sub ht, he.sub hd⟩

theorem mul (hf : EndScaled k f) (hg : EndScaled m g) : EndScaled (k+m) (fun p => f p * g p) := by
  obtain ⟨F, hs, he⟩ := hf
  obtain ⟨G, ht, hd⟩ := hg
  exact ⟨_, hs.mul ht, he.mul hd⟩

theorem const (c : ℝ) : EndScaled 0 (fun _ => c) :=
  ⟨_, ADM.Scaled.const c, EventuallyEq.refl _ _⟩

theorem sum {ι : Type*} [Fintype ι] {f : ι → Event → ℝ} (hf : ∀ i, EndScaled k (f i)) :
    EndScaled k (fun p => ∑ i, f i p) := by
  unfold EndScaled at hf
  choose F hF he using hf
  refine ⟨_, ADM.Scaled.sum hF, ?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with p hp
  exact Finset.sum_congr rfl fun i _ => hp i

theorem uniform {ι : Type*} [Fintype ι] {f : ι → Event → ℝ} (hf : ∀ i, EndScaled k (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in atEnd, ∀ i, |f i p| ≤ C / eucR (spat p) ^ k := by
  unfold EndScaled at hf
  choose F hF he using hf
  have hb (i : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in atEnd,
      |f i p| ≤ C / eucR (spat p) ^ k := by
    obtain ⟨C, hC, hd⟩ := (hF i).decays
    refine ⟨C, hC, ?_⟩
    filter_upwards [he i, atEnd_space.eventually hd] with p hp h
    rw [hp, ← Real.norm_eq_abs, ← space_norm]
    exact h
  choose C hC hd using hb
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hd] with p hp
  intro i
  exact (hp i).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (pow_nonneg (eucR_nonneg _) _))

end EndScaled

section ADM

variable {g : Spacetime} {m t : ℝ}

private theorem endScaled_of_stationary {k : ℕ} {F : Matrix (Fin 4) (Fin 4) ℝ → ℝ}
    (h : ADM.StationaryFalloff m g t) (hf : ADM.Scaled k (fun y => F (g (ADM.event t y)))) :
    EndScaled k (fun p => F (g p)) :=
  ⟨_, hf, Eventually.of_forall fun p => congrArg F (h.stationary p)⟩

theorem endScaled_metric (h : ADM.StationaryFalloff m g t) (i j : Fin 4) :
    EndScaled 1 (fun p => g p i j - eta4 i j) := by
  refine endScaled_of_stationary (F := fun A => A i j - eta4 i j) h ?_
  have hc := ADM.scaled_coulomb (2 * m)
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
  · apply ((h.time.weaken (show 1 ≤ 2 by decide)).add hc).congr
    refine Eventually.of_forall fun y => ?_
    rw [eta4, blk4_zero_zero]
    ring
  · rw [eta4, blk4_zero_succ]
    simpa using (h.mixed l).weaken (show 1 ≤ 2 by decide)
  · rw [eta4, blk4_succ_zero]
    apply ((h.mixed k).weaken (show 1 ≤ 2 by decide)).congr
    filter_upwards [h.symmetric] with y hy
    simp only [Pi.zero_apply, sub_zero]
    exact symm_apply_of_transpose hy 0 k.succ
  · have hp := hc.mul (ADM.Scaled.const ((1 : Matrix (Fin 3) (Fin 3) ℝ) k l))
    apply ((h.space k l).weaken (show 1 ≤ 2 by decide) |>.add hp).congr
    refine Eventually.of_forall fun y => ?_
    simp only [eta4, blk4_succ_succ, ADM.slice_apply]
    ring

theorem endScaled_derivative (h : ADM.StationaryFalloff m g t) (i j k : Fin 4) :
    EndScaled 2 (pd i (fun p => g p j k)) := by
  have e : pd i (fun p => g p j k - eta4 j k) = pd i (fun p => g p j k) := by
    funext p
    simp only [pd, fderiv_sub_const]
  rw [← e]
  exact (endScaled_metric h j k).derivative i

theorem endScaled_connection (h : ADM.StationaryFalloff m g t) (k i j : Fin 4) :
    EndScaled 2 (christoffel g (fun z => (g z)⁻¹) k i j) := by
  have hi (a l : Fin 4) : EndScaled 0 (fun p => (g p)⁻¹ a l) :=
    endScaled_of_stationary (F := fun A => A⁻¹ a l) h (h.inverse_scaled a l)
  rw [christoffel_eq]
  refine (EndScaled.const (1 / 2)).mul (m := 2) (EndScaled.sum (f := fun l p =>
    (g p)⁻¹ k l * (pd i (fun z => g z l j) p + pd j (fun z => g z l i) p -
      pd l (fun z => g z i j) p)) fun l => ?_)
  exact (hi k l).mul (((endScaled_derivative h i l j).add
    (endScaled_derivative h j l i)).sub (endScaled_derivative h l i j))

theorem endMetricC3 (h : ADM.StationaryFalloff m g t) :
    ∀ᶠ p in atEnd, MetricC3 g (fun z => (g z)⁻¹) p := by
  have hg (i j : Fin 4) : EndScaled 0 (fun p => g p i j) :=
    endScaled_of_stationary (F := fun A => A i j) h (h.metric_scaled i j)
  have hi (i j : Fin 4) : EndScaled 0 (fun p => (g p)⁻¹ i j) :=
    endScaled_of_stationary (F := fun A => A⁻¹ i j) h (h.inverse_scaled i j)
  have hs : ∀ᶠ p in atEnd, (g p)ᵀ = g p := by
    filter_upwards [atEnd_space.eventually h.symmetric] with p hp
    rw [h.stationary p]
    exact hp
  have hu : ∀ᶠ p in atEnd, IsUnit (g p).det := by
    filter_upwards [atEnd_space.eventually h.nondegenerate] with p hp
    rw [h.stationary p]
    exact hp
  filter_upwards [atEnd_eventually_nhds hs, atEnd_eventually_nhds hu,
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr fun j => (hg i j).smooth),
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr fun j => (hi i j).smooth)]
      with p h₁ h₂ h₃ h₄
  exact ⟨fun i j => (h₃ i j).of_le (by simp), fun i j => (h₄ i j).of_le (by simp),
    h₂.mono fun _ hq => Matrix.mul_nonsing_inv _ hq, h₁⟩

end ADM

/-- All four-dimensional bounds follow from the stationary inverse-radius
profiles on any one time section. -/
theorem coordinateFalloff {g : Spacetime} {m t : ℝ} (h : ADM.StationaryFalloff m g t) :
    CoordinateFalloff g := by
  refine ⟨endMetricC3 h, ?_, ?_⟩
  · refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    exact (endScaled_of_stationary (F := fun A => A i j) h (h.metric_scaled i j)).stationary
  obtain ⟨C₁, hp₁, h₁⟩ := EndScaled.uniform (f := fun a : Fin 4 × Fin 4 =>
    fun p => g p a.1 a.2 - eta4 a.1 a.2) fun a => endScaled_metric h a.1 a.2
  obtain ⟨C₂, hp₂, h₂⟩ := EndScaled.uniform (f := fun a : Fin 4 × Fin 4 × Fin 4 =>
    pd a.1 (fun z => g z a.2.1 a.2.2)) fun a => endScaled_derivative h a.1 a.2.1 a.2.2
  obtain ⟨C₃, hp₃, h₃⟩ := EndScaled.uniform (f := fun a : Fin 4 × Fin 4 × Fin 4 =>
    christoffel g (fun z => (g z)⁻¹) a.1 a.2.1 a.2.2) fun a =>
      endScaled_connection h a.1 a.2.1 a.2.2
  obtain ⟨C₄, hp₄, h₄⟩ := EndScaled.uniform (f := fun a : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    pd a.1 (christoffel g (fun z => (g z)⁻¹) a.2.1 a.2.2.1 a.2.2.2)) fun a =>
      (endScaled_connection h a.2.1 a.2.2.1 a.2.2.2).derivative a.1
  refine ⟨1+C₁+C₂+C₃+C₄, by positivity, ?_⟩
  filter_upwards [h₁,h₂,h₃,h₄] with p he₁ he₂ he₃ he₄
  have hp := eucR_nonneg (spat p)
  refine ⟨fun i j => ?_, fun i j k => ?_, fun i j k => ?_, fun i j k l => ?_⟩
  · have e := he₁ (i,j)
    rw [pow_one] at e
    exact e.trans (div_le_div_of_nonneg_right (by linarith) hp)
  · exact (he₂ (i,j,k)).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · exact (he₃ (i,j,k)).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · exact (he₄ (i,j,k,l)).trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hp _))

end StationaryEnds.Marked
