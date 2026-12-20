module

public import StationaryEnds.RiemannianAppendix.CalibrationGeodesic

/-!
# Intrinsic length on a compact region

No uniform injectivity estimate is imposed on the boundary or the
region. In the interior the ambient and intrinsic metrics agree near
each point, which identifies the minimizing arms with geodesic arcs.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X P : Type*} [MetricSpace X] [MetricSpace P]

structure Domain (P X : Type*) [MetricSpace P] [MetricSpace X] where
  i : P → X
  π : X → P
  left : Function.LeftInverse π i
  inclusion : ∀ x y, dist (i x) (i y) ≤ dist x y
  paths : ∀ p : ℝ → X, ContinuousOn p (Icc 0 1) → MapsTo p (Icc 0 1) (range i) →
    eVariationOn (π ∘ p) (Icc 0 1) ≤ eVariationOn p (Icc 0 1)
  shortest : HasMinimizers P

namespace Domain

variable (B : Domain P X)

theorem cont : Continuous B.i := by
  have h : LipschitzWith 1 B.i := by
    apply LipschitzWith.of_dist_le_mul
    simpa using B.inclusion
  exact h.continuous

theorem inv {x : X} (hx : x ∈ range B.i) : B.i (B.π x) = x := by
  obtain ⟨y,rfl⟩ := hx
  rw [B.left y]

theorem inside [CompactSpace P] : ContinuousOn B.π (range B.i) := by
  rw [(B.cont.isClosedEmbedding B.left.injective).isEmbedding.continuousOn_iff]
  exact continuousOn_id.congr (fun _ hx => B.inv hx)

theorem open_inside [CompactSpace P] {x : X} (hx : x ∈ interior (range B.i)) :
    ContinuousAt B.π x :=
  (B.inside x (interior_subset hx)).continuousAt (mem_interior_iff_mem_nhds.mp hx)

theorem equal (H : HasMinimizers X) {x y : P} {r : ℝ}
    (hx : ball (B.i x) r ⊆ range B.i) (hy : dist (B.i x) (B.i y) < r) :
    dist x y = dist (B.i x) (B.i y) := by
  obtain ⟨p,hp,h₀,h₁,hl⟩ := H (B.i x) (B.i y)
  have hm : MapsTo p (Icc 0 1) (range B.i) := by
    intro t ht
    apply hx
    rw [mem_ball,← h₀]
    have hs : BoundedVariationOn p (Icc 0 1) := ne_of_lt (hl.trans_lt ENNReal.ofReal_lt_top)
    exact ((hs.dist_le ht (left_mem_Icc.mpr zero_le_one)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq
        (ENNReal.toReal_ofReal dist_nonneg))).trans_lt hy
  have he := (eVariationOn.edist_le (B.π ∘ p)
    (left_mem_Icc.mpr (zero_le_one' ℝ)) (right_mem_Icc.mpr zero_le_one)).trans
      ((B.paths p hp hm).trans hl)
  rw [Function.comp_apply,h₀,B.left x,Function.comp_apply,h₁,B.left y,edist_dist] at he
  exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp he) (B.inclusion x y)

theorem margin {q : ℝ → P} {L : ℝ} (hq : ContinuousOn q (Icc 0 L))
    (h : ∀ t ∈ Icc (0:ℝ) L, B.i (q t) ∈ interior (range B.i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0:ℝ) L, ball (B.i (q t)) r ⊆ range B.i := by
  have hc := isCompact_Icc.image_of_continuousOn (B.cont.comp_continuousOn hq)
  obtain ⟨r,hr,hd⟩ := hc.exists_thickening_subset_open isOpen_interior
    (show (B.i ∘ q) '' Icc 0 L ⊆ interior (range B.i) from image_subset_iff.mpr h)
  exact ⟨r,hr,fun t ht => (ball_subset_thickening (mem_image_of_mem _ ht) r).trans
    (hd.trans interior_subset)⟩

open Blowdown MetricConnection StationaryEnds.Completeness

variable {F : C(P,Circle)} {p : ℝ → P} {u : ℝ → ℝ} {d M : ℝ}
    [MeasurableSpace X] [ProperSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X} {g : E3 → Bil3}
    (C : MetricConnection g) (h : Physical μ Φ g) (ha : LengthApprox Φ g)

include C h ha

theorem ambient_segments : HasMinimizers X := by
  intro x y
  obtain ⟨A⟩ := Exponential.nonempty h C x
  obtain ⟨v,hv,hn⟩ := A.reaches h ha y
  refine ⟨Φ ∘ A.ray v,Φ.continuous.comp_continuousOn 
    (fun t _ => (A.tangent v t).continuousAt.continuousWithinAt),
    by simp [Exponential.ray,A.base],by simp [Exponential.ray,hv],?_⟩
  have he := variation_bound (p := Φ ∘ A.ray v) (u := fun t => t*‖v‖)
    (fun s _ t _ hst => by
      have ht := h.segment_length hst (A.geodesic v s t).admissible
      simp only [A.speed,Real.sqrt_sq_eq_abs,abs_norm,intervalIntegral.integral_const,
        smul_eq_mul,sub_mul] at ht
      exact ht)
  simpa [← hn,dist_comm] using he

theorem arm (A : MinArc F d p u) (hM : 0 < M) (ht : Tight F M) (hd : 0 < d)
    (hi : ∀ t ∈ Icc (0:ℝ) (1/2), B.i (p t) ∈ interior (range B.i)) :
    ∃ G : ComparisonArc C, (∀ t ∈ Icc (0:ℝ) 1, Φ (G.q t) = B.i (p (1/2 - t/2))) ∧
      ∀ t, g (G.q t) (G.u t) (G.u t) = (d/2)^2 := by
  let a := fun s : ℝ => (d/2-s)/d
  let q := p ∘ a
  have ham (s : ℝ) (hs : s ∈ Icc 0 (d/2)) : a s ∈ Icc (0:ℝ) (1/2) :=
    ⟨div_nonneg (sub_nonneg.mpr hs.2) hd.le,
      (div_le_iff₀ hd).mpr (by linarith [hs.1])⟩
  have hc : ContinuousOn q (Icc 0 (d/2)) :=
    A.cont.comp (by unfold a; fun_prop)
      (fun _ hs => Icc_subset_Icc le_rfl (by norm_num : (1:ℝ)/2 ≤ 1) (ham _ hs))
  obtain ⟨r,hr,hm⟩ := B.margin hc (fun s hs => hi _ (ham _ hs))
  obtain ⟨ε,hε,he⟩ := A.local_unit ht hM B.shortest hd
  have hs (s t : ℝ) (h₀ : 0 ≤ s) (hst : s ≤ t) (h₁ : t ≤ d/2)
      (hε' : t-s < min ε r) :
      dist (B.i (q t)) (B.i (q s)) = t-s := by
    have hk : dist (d/2-t) (d/2-s) = t-s := by
      rw [Real.dist_eq,abs_sub_comm,show d/2-s-(d/2-t) = t-s by ring,
        abs_of_nonneg (sub_nonneg.mpr hst)]
    have he' : dist (q t) (q s) = t-s :=
      (he _ ⟨by linarith,by linarith⟩ _ ⟨by linarith,by linarith⟩
        (by rw [hk]; exact (lt_min_iff.mp hε').1)).trans hk
    rw [← B.equal (ambient_segments C h ha) (hm t ⟨h₀.trans hst,h₁⟩)
      ((B.inclusion _ _).trans_lt (he'.trans_lt (lt_min_iff.mp hε').2)),he']
  obtain ⟨G,hg,hv⟩ := local_comparison h ha C (B.i ∘ q) (half_pos hd) (lt_min hε hr) hs
  refine ⟨G,fun t h' => ?_,hv⟩
  have heq : a (t*(d/2)) = 1/2-t/2 := by unfold a; field_simp
  simpa only [Function.comp_apply,q,heq] using hg _ h'
end Domain

end StationaryEnds.RiemannianAppendix.Cut.Calibration
