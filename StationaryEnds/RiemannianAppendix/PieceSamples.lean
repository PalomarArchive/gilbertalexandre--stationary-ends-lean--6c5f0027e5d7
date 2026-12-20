module

public import StationaryEnds.RiemannianAppendix.PartitionHessian

/-!
# Construction of the distance samples on actual compact pieces
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff

namespace Cut.Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X} {i : J.Index}
variable (Q : Controls g Φ D L)
variable {N : ℕ} {K : ℝ} (U : AnnularNet o (decade n J.k) (thickness w L) N)
variable (H : Uniform N D w L K)
variable (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K)

variable {b M δ : ℝ} {l : ℕ}

open Kernel

include U H in
theorem controlled_net (hδ : 0 < δ) {m : ℕ}
    (V : AnnularNet o (decade n J.k) (mesh δ K) m)
    (hs : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ K) →
      (∀ x y, dist (f x) (f y) ≤ K / decade n J.k * dist x y) →
        ∃ u : X → ℝ, (∀ x, |u x - f x| ≤ δ/20) ∧
          ScalarControl C Φ o 1 (decade n J.k) b M u) :
    ∃ l ≤ m, ∃ S : NetDistances (J.Point Q) l δ,
      Nonempty (S.Extension C Φ o (J.domain Q).e (decade n J.k) b M) := by
  obtain ⟨l,hl,c,hc⟩ := J.metric_net Q U H hδ V
  choose u hu using hc
  have hj (i : Fin l) : ∃ v : X → ℝ,
      (∀ p, |v ((J.domain Q).e p) - dist p (c i)| ≤ δ/20) ∧
        ScalarControl C Φ o 1 (decade n J.k) b M v := by
    obtain ⟨f,h₀,h₁,h₂,h₃⟩ := J.distance_extension Q U H (c i)
    obtain ⟨v,hv,hv'⟩ := hs f h₀ h₁ h₂
    exact ⟨v,fun p => by rw [← h₃ p]; exact hv _,hv'⟩
  choose v hv hv' using hj
  have hcont (i) : Continuous (v i ∘ (J.domain Q).e) := by
    have he : v i ∘ (J.domain Q).e =
        (v i ∘ Φ) ∘ (Φ.symm ∘ (J.domain Q).e) := by
      funext x
      simp
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousAt.comp
    · exact ((hv' i).smooth _ (by rw [one_mul]; exact J.far Q x)).continuousAt
    exact (Φ.symm.continuous.comp (J.domain Q).continuous).continuousAt
  exact ⟨l,hl,⟨hδ,c,u,hu,fun i => v i ∘ (J.domain Q).e,hcont,hv⟩,
    ⟨⟨v,fun _ => rfl,J.far Q,hv'⟩⟩⟩

variable {S : NetDistances (J.Point Q) l δ}
    (E : S.Extension C Φ o (J.domain Q).e (decade n J.k) b M)
include E

theorem sample_tangent (j : Fin l) (i : Fin J.count) :
    ContDiff ℝ 2 (S.d j ∘ ((J.block Q U H Y W).G.parameter i).φ) := by
  let O := Y (J.enumerate i)
  have he (z : Plane) : Φ.symm ((J.domain Q).e (((J.block Q U H Y W).G.parameter i).φ z)) =
      O.A.u z := by
    have h := J.central_parameter Q U H O z
    rw [O.center] at h
    exact Φ.injective ((Φ.apply_symm_apply _).trans h.symm)
  have hd : S.d j ∘ ((J.block Q U H Y W).G.parameter i).φ = (E.f j ∘ Φ) ∘ O.A.u := by
    funext z
    rw [E.restrict]
    simp only [Function.comp_apply,← he z,Φ.apply_symm_apply]
    rfl
  rw [hd,contDiff_iff_contDiffAt]
  intro z
  have ht : ContDiffAt ℝ ∞ (E.f j ∘ Φ) (O.A.u z) := he z ▸ E.smooth j _
  exact (ht.of_le (by simp)).comp z O.A.smooth.contDiffAt

theorem sample_lip (hb : 0 < b) (hm : 0 ≤ M) (j : Fin l) (x y : J.Point Q) :
    dist (S.d j x) (S.d j y) ≤ 2*M/b * dist x y := by
  have hR := decade_pos n J.k
  have h₁ := (E.control j).lip h Q.length hb hR hm
    (show 1 * decade n J.k ≤ dist ((J.domain Q).e x) o by rw [one_mul]; exact E.exterior x)
    (show 1 * decade n J.k ≤ dist ((J.domain Q).e y) o by rw [one_mul]; exact E.exterior y)
  rw [E.restrict]
  refine h₁.trans ((mul_le_mul_of_nonneg_left ((J.domain Q).ambient x y)
    (by positivity)).trans (le_of_eq ?_))
  field_simp

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
