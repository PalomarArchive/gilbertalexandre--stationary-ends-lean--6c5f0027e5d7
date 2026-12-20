module

public import StationaryEnds.RiemannianAppendix.QuantitativeSamples
public import StationaryEnds.RiemannianAppendix.PartitionHessian

/-!
# Uniform partitions on all sufficiently far pieces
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

open Kernel
variable [NoncompactSpace X] {B : CurvatureTower C} {N : ℕ} {K δ : ℝ}

/-- The physical partition and both families of its lifts use a fixed
number of charts, even when the pieces at infinity collapse. -/
theorem uniform_partitions (hd : B.Decay Φ o r₀) (h : Physical μ Φ g)
    (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀) (hw : 0 < w) (hw' : w ≤ 1)
    (Q : Controls g Φ D L) (ha : 0 < a) (σ : Averages X) (H : Uniform N D w L K)
    (hδ : 0 < δ) :
    ∃ m r : ℕ, ∃ B' : ℝ, 1 ≤ B' ∧ ∃ D' : ℝ, 1 ≤ D' ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : MetricSequence C Φ o σ n a D w L, ∀ J : Truncation A h hw G,
        ∀ (U : AnnularNet o (decade n J.k) (thickness w L) N)
          (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K),
          ∃ l ≤ m, ∃ T : NetPartition (J.Point Q) l δ,
            T.Ambient C Φ (J.domain Q).e J.S (decade n J.k) B' ∧
            (∀ i, T.Tangential ((J.block Q U H Y W).G.parameter i) D') ∧
            Nonempty (NormalLifts T (J.block Q U H Y W).G.parameter r D') := by
  have hK := H.pos
  have ht := thickness_pos hw Q.L_pos
  obtain ⟨a₁,ha₁,_,F,_,hj⟩ := hd.charts h one_pos one_pos one_pos
  obtain ⟨a₂,ha₂,_,hg⟩ := uniform_scalar (M:=K) hd h one_pos hK
    (show 0 < δ/20 by positivity)
  let b := min (min a₁ a₂) (min a (thickness w L))
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ min a₁ a₂ := min_le_left _ _
  have hb₂ : b ≤ min a (thickness w L) := min_le_right _ _
  obtain ⟨L',hL',hs⟩ := hg b hb (le_min_iff.mp hb₁).2
  let c := min 1 (δ/2/(K*b))
  have hc : c ∈ Ioc (0:ℝ) 1 := ⟨by unfold c; positivity,min_le_left _ _⟩
  have h₀ : K*b*c ≤ δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (mul_pos hK hb)).mp (min_le_right _ _)
  obtain ⟨ρ,hρ,M,hM,hf⟩ := uniform_pairs ha hb (le_min_iff.mp hb₂).1 (le_min_iff.mp hb₂).2 hw' hc
  obtain ⟨m,hm⟩ := G.nets hr (mesh_pos hδ hK)
  obtain ⟨r,hr'⟩ := G.nets hr (mesh_pos hρ hK)
  obtain ⟨B',hB',hA⟩ := NetDistances.ambient_bound (C:=C) (Φ:=Φ) (o:=o) m δ hL' hb
  let T := max L' (max (2*L'/b) (max (4*K^2)
    (max (K * Real.sqrt (F 0) * b * M) (liftOrder.factorial * L' * M^liftOrder))))
  have h₁ : L' ≤ T := le_max_left _ _
  have ⟨h₂,h₃,h₄,h₅⟩ : 2*L'/b ≤ T ∧ 4*K^2 ≤ T ∧
      K * Real.sqrt (F 0) * b * M ≤ T ∧ liftOrder.factorial * L' * M^liftOrder ≤ T := by
    simpa only [max_le_iff] using (show max (2*L'/b) (max (4*K^2)
      (max (K * Real.sqrt (F 0) * b * M) (liftOrder.factorial * L' * M^liftOrder))) ≤ T
      from le_max_right _ _)
  obtain ⟨D',hD',hT⟩ := NetDistances.samples_bound δ m (hL'.trans h₁)
  refine ⟨m,Fintype.card (Fin r × Bool),B',hB',D',hD',?_⟩
  filter_upwards [far_decade hj,far_decade hs,far_decade hm,far_decade hr']
    with n hjet hscalar hmesh hsmall A J U Y W
  obtain ⟨l,hl,S,⟨E⟩⟩ := J.controlled_net Q U H hδ (hmesh J.k) (hscalar J.k)
  obtain ⟨Z⟩ := J.piece_samples Q U H Y W E (fun p hp E z hz => by
      have hp' : 1 * decade n J.k ≤ dist p o := by
        rw [one_mul]
        exact le_of_not_gt fun hh => (J.annulus hp).2 (mem_ball.mpr hh)
      exact ((hjet J.k b hb (le_min_iff.mp hb₁).1 p hp' E z hz).2 0).value) (hf J Q) hb hc.2 hρ
    hM (zero_le_one.trans hL') h₀ h₁ h₂ h₃ h₄ h₅ (hsmall J.k)
  · exact ⟨l,hl,S.partition,hA _ l S _ (J.domain Q).image (decade_pos _ _) hl E
      (Exponential.nonempty h C),hT _ _ _ _ S _ hl Z⟩

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
