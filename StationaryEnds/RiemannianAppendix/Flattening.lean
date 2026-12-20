module

public import StationaryEnds.RiemannianAppendix.HalfCover

/-!
# Uniform charts covering a sublevel set and its boundary
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff NNReal

namespace Straighten

variable {r D B : ℝ} {k : ℕ}

/-- The two charts have the same centre. The one indexed by `true`
stays on the boundary. Both have uniformly bounded derivatives. -/
structure Flattening (P : Phase k D) (c r B : ℝ) where
  φ : Bool → E3 → E3
  origin : ∀ b, φ b 0 = 0
  size : ∀ b, ∀ z ∈ closedBall (0:E3) 3, φ b z ∈ closedBall (0:E3) c
  side : ∀ b, ∀ z ∈ closedBall (0:E3) 3, P.f (φ b z) ≤ 0
  face : ∀ z ∈ closedBall (0:E3) 3, P.f (φ true z) = 0
  jets : ∀ b, ∀ z ∈ closedBall (0:E3) 3, JetAt k B (φ b) z
  cover : ∀ b : Bool, ∀ x ∈ closedBall (0:E3) r, P.f x ≤ 0 → (b = true → P.f x = 0) →
    ∃ z ∈ closedBall (0:E3) 1, φ b z = x

theorem Flattening.lip {c : ℝ} {P : Phase k D} (F : Flattening P c r B)
    (hk : 1 ≤ k) (b : Bool) {x y : E3}
    (hx : x ∈ closedBall (0:E3) 3) (hy : y ∈ closedBall (0:E3) 3) :
    dist (F.φ b x) (F.φ b y) ≤ B * dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall (0:E3) 3).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (F.jets b z hz).smooth.differentiableAt (by simp))
    (fun z hz => ((F.jets b z hz).mono hk le_rfl).deriv.value) hy hx

theorem flatten (hk : 2 ≤ k) (hD : 1 ≤ D) {c : ℝ} (hc : 0 < c) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∃ B : ℝ, 1 ≤ B ∧ ∀ P : Phase k D, Nonempty (Flattening P c r B) := by
  obtain ⟨d,⟨hd,hd'⟩,A,hA,ha⟩ := Phase.inverse hk hD
  obtain ⟨M,hM,hm⟩ := Phase.half_jets hk hD
  have hm₀ : 0 < M := by linarith
  let s := min d (c/2) / M
  have hs : 0 < s := by unfold s; positivity
  have hd₀ : s*M ≤ d := by unfold s; rw [div_mul_cancel₀ _ hm₀.ne']; exact min_le_left _ _
  have hc₀ : s*M ≤ c/2 := by unfold s; rw [div_mul_cancel₀ _ hm₀.ne']; exact min_le_right _ _
  obtain ⟨r,⟨hr,hr'⟩,hcov⟩ := Phase.half_cover hk hD hs
  let B := (k.factorial:ℝ) * A * (1:ℝ)^k
  refine ⟨min d r,⟨lt_min hd hr,(min_le_right _ _).trans hr'⟩,max B 1,le_max_right _ _,fun P => ?_⟩
  obtain ⟨I⟩ := ha P
  let g (b : Bool) := s • P.half b
  have hj (b : Bool) (z) (hz : z ∈ closedBall (0:E3) 3) :
      JetAt k (s*M) (g b) z := by
    simpa only [abs_of_pos hs] using (hm P b z hz).smul s
  have hg (b : Bool) (z) (hz : z ∈ closedBall (0:E3) 3) :
      g b z ∈ closedBall (0:E3) d := by
    rw [mem_closedBall,dist_zero_right]
    exact (hj b z hz).value.trans hd₀
  have hv (b : Bool) (z) (hz : z ∈ closedBall (0:E3) 3) :
      P.f (I.G (g b z)) = s * (-(if b then 0 else (P.L z)^2)) := by
    have h := I.right _ (hg b z hz)
    rw [P.decompose] at h
    have e := congrArg (fun x => P.L x) h
    change P.L (_ + _ • _) = P.L (s • P.half b z) at e
    rwa [map_add,P.L_proj,zero_add,map_smul,P.Lv,smul_eq_mul,mul_one,map_smul,
      P.L_half,smul_eq_mul] at e
  refine ⟨fun b => I.G ∘ g b,fun b => ?_,fun b z hz => ?_,fun b z hz => ?_,
    fun z hz => ?_,fun b z hz => ?_,fun b x hx hf ht => ?_⟩
  · simp [g,P.half_zero,I.origin]
  · have h := I.lip (g b z) 0
    rw [I.origin,dist_zero_right,dist_zero_right] at h
    rw [mem_closedBall,Function.comp_apply,dist_zero_right]
    linarith [(hj b z hz).value]
  · rw [Function.comp_apply,hv b z hz]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (neg_nonpos.mpr (by split <;> positivity))
  · simp [hv true z hz]
  · exact ((I.jets _ (hg b z hz)).comp
      ((hj b z hz).mono le_rfl (by linarith : s*M ≤ 1)) (by linarith) le_rfl).mono le_rfl
      (le_max_left B 1)
  · obtain ⟨z,hz,he⟩ := hcov P b x (closedBall_subset_closedBall (min_le_right d r) hx) hf ht
    exact ⟨z,hz,by rw [Function.comp_apply,show g b z = _ from he,
      I.left _ (closedBall_subset_closedBall (min_le_left d r) hx)]⟩

end Straighten

end StationaryEnds.RiemannianAppendix.Cut
