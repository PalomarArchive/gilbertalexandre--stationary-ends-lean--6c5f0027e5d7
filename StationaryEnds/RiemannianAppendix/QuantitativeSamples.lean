module

public import StationaryEnds.RiemannianAppendix.PairedCover
public import StationaryEnds.RiemannianAppendix.AngularSpeed

/-!
# Quantitative sampling on each piece of a truncated end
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


open Kernel

variable {b c ρ M B δ : ℝ} {m l : ℕ}

include U H in
theorem fixed_net (hρ : 0 < ρ) (V : AnnularNet o (decade n J.k) (mesh ρ K) m) :
    ∃ p : Fin m → J.Point Q, ∀ q, ∃ i, dist q (p i) < ρ := by
  obtain ⟨r,hr,v,hv⟩ := J.metric_net Q U H hρ V
  let p := (J.domain Q).point _ J.connected.nonempty.choose_spec
  refine ⟨fun i => if hi : i.val < r then v ⟨i,hi⟩ else p,fun q => ?_⟩
  obtain ⟨i,hi⟩ := hv q
  exact ⟨i.castLE hr,by simpa only [Fin.val_castLE,dite_eq_left i.isLt] using hi⟩

theorem parameter_speed {T : ℝ} (ht : 4*K^2 ≤ T) (j : Fin J.count) :
    ((J.block Q U H Y W).G.parameter j).SpeedArea T := by
  let O := Y (J.enumerate j)
  let A := (J.block Q U H Y W).G.parameter j
  have h : A.SpeedArea (4*K^2) := O.A.speed_area (J.face _) (J.collar Q U H O) H.pos.le
  intro z hz
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h z hz
  exact ⟨a,b,c,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right ht (A.positive z).le)⟩

/-- The constants depend only on the two net meshes, the controlled
distance functions and the metric estimates on the fixed normal scale. -/
theorem piece_samples {D' T : ℝ} {S : NetDistances (J.Point Q) l δ}
    (E : S.Extension C Φ o (J.domain Q).e (decade n J.k) b D')
    (hd : ∀ p ∈ J.S, ∀ A : C.Exponential Φ p, ∀ z ∈ closedBall (0:E3) 1,
      ‖scaledPullback g (b*decade n J.k) (chart A b (decade n J.k)) z‖ ≤ B)
    (hf : ∀ p ∈ J.S, Nonempty (J.LiftPair p b c ρ M))
    (hb : 0 < b) (hc : c ≤ 1) (hρ : 0 < ρ) (hm : 1 ≤ M) (hd' : 0 ≤ D')
    (h₀ : K*b*c ≤ δ/2)
    (h₁ : D' ≤ T) (h₂ : 2*D'/b ≤ T) (h₃ : 4*K^2 ≤ T)
    (h₄ : K * Real.sqrt B * b * M ≤ T) (h₅ : liftOrder.factorial * D' * M^liftOrder ≤ T)
    (V : AnnularNet o (decade n J.k) (mesh ρ K) m) :
    Nonempty (S.Samples (J.block Q U H Y W).G.parameter (Fintype.card (Fin m × Bool)) T) := by
  obtain ⟨p,hp⟩ := J.fixed_net Q U H hρ V
  let F : ∀ i, J.LiftPair ((J.domain Q).e (p i)) b c ρ M :=
    fun i => (hf _ (p i).mem).some
  let e := Fintype.equivFin (Fin m × Bool)
  refine ⟨fun i y => ?_,fun i x y => (J.sample_lip Q E hb hd' i x y).trans
      (mul_le_mul_of_nonneg_right h₂ dist_nonneg),fun i j => J.sample_tangent Q U H Y W E j i,
    J.parameter_speed Q U H Y W h₃,fun i => J.paired Q F (e.symm i),fun i u hu v hv => ?_,
    fun i z hz => ?_,fun i j z hz => ?_,fun q => ?_,fun j z => ?_⟩
  · rw [E.restrict,Function.comp_apply]
    obtain ⟨A⟩ := Exponential.nonempty h C ((J.domain Q).e y)
    exact ((E.control i).value (by rw [one_mul]; exact E.exterior y) A).trans h₁
  · let L := F (e.symm i).1
    exact (L.distortion J Q U H _ hb hc (hd L.p L.mem L.E) hu hv).trans
      (mul_le_mul_of_nonneg_right h₄ dist_nonneg)
  · exact ((F (e.symm i).1).radius J Q U H _ hb hz).trans h₀
  · exact ((F (e.symm i).1).data_jets J Q E hc hm hd' _ j hz).mono le_rfl h₅
  · obtain ⟨i,hi⟩ := J.paired_cover Q F hp q
    exact ⟨e i,by rw [Equiv.symm_apply_apply]; exact hi⟩
  · obtain ⟨i,hi⟩ := J.paired_boundary Q U H Y W F hp j z
    exact ⟨e i,by rw [Equiv.symm_apply_apply]; exact hi⟩

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
