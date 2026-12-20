module

public import StationaryEnds.RiemannianAppendix.TangentPartition

/-!
# Restricting normal charts and the uniform partition estimates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric Real
open scoped ContDiff

variable {P : Type} [MetricSpace P] {n N : ℕ} {δ M : ℝ}

namespace NetDistances

/-- Keep a margin around the two closed balls used for Sard estimates. -/
def clip (x : E3) := (3 / max 3 ‖x‖) • x

theorem clip_eq {x : E3} (h : x ∈ closedBall (0:E3) 2) : clip =ᶠ[𝓝 x] id := by
  have hx : x ∈ ball (0:E3) 3 := closedBall_subset_ball (by norm_num : (2:ℝ) < 3) h
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [mem_ball,dist_zero_right] at hy
  simp [clip,max_eq_left hy.le]

theorem clip_mem (x : E3) : clip x ∈ closedBall (0:E3) 3 := by
  have hp : 0 < max 3 ‖x‖ := by positivity
  rw [mem_closedBall,dist_zero_right,clip,norm_smul,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

theorem clip_lip (x y : E3) : dist (clip x) (clip y) ≤ 2*dist x y := by
  let a := max 3 ‖x‖
  let b := max 3 ‖y‖
  have ha : 3 ≤ a := le_max_left _ _
  have hb : 3 ≤ b := le_max_left _ _
  have h₁ : 0 < a := by linarith
  have h₂ : 0 < b := by linarith
  have h₃ : |b-a| ≤ ‖x-y‖ := by
    have ht := abs_norm_sub_norm_le x y
    have hn := norm_nonneg (x-y)
    rw [abs_le] at ht ⊢
    unfold a b
    grind
  rw [dist_eq_norm,dist_eq_norm]
  have hd : clip x - clip y = (3/a) • (x-y) + ((3/a)-(3/b)) • y := by
    change (3/a) • x - (3/b) • y = _
    rw [smul_sub,sub_smul]
    abel
  rw [hd,two_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h₁).mpr ha)
  rw [norm_smul,Real.norm_eq_abs,show 3/a-3/b = (3/a)*(b-a)/b by field_simp,
    abs_div,abs_mul,abs_of_pos (show 0 < 3/a by positivity),abs_of_pos h₂,
    div_mul_eq_mul_div,div_le_iff₀ h₂]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _)
    ((div_le_one h₁).mpr ha)).trans h₃) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)

variable {r b : ℕ}

/-- Local data from metric charts. No smoothness is required outside
the region used by the normal lift. -/
structure Samples (A : NetDistances P n δ) (T : Fin b → TorusParameter P)
    (r : ℕ) (M : ℝ) where
  value : ∀ i x, ‖A.d i x‖ ≤ M
  lip : ∀ i x y, dist (A.d i x) (A.d i y) ≤ M * dist x y
  tangential : ∀ i j, ContDiff ℝ 2 (A.d j ∘ (T i).φ)
  speed : ∀ i, (T i).SpeedArea M
  φ : Fin r → E3 → P
  distortion : ∀ i, ∀ x ∈ closedBall (0:E3) 3, ∀ y ∈ closedBall (0:E3) 3,
    dist (φ i x) (φ i y) ≤ M * dist x y
  radius : ∀ i, ∀ x ∈ closedBall (0:E3) 1, dist (φ i x) (φ i 0) ≤ δ/2
  jets : ∀ i j, ∀ x ∈ closedBall (0:E3) 2, JetAt liftOrder M (A.d j ∘ φ i) x
  cover : ∀ p, ∃ i, ∃ x ∈ closedBall (0:E3) 1, φ i x = p
  boundary : ∀ m z, ∃ i, ∃ x ∈ closedBall (0:E3) 1, φ i x = (T m).φ z ∧
    ∀ᶠ y in 𝓝 x, φ i y ∈ range (T m).φ

theorem samples_bound (δ : ℝ) (N : ℕ) (hM : 1 ≤ M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (P : Type) [MetricSpace P] (n b r : ℕ)
      (A : NetDistances P n δ) (T : Fin b → TorusParameter P),
      n ≤ N → Samples A T r M → (∀ m, A.partition.Tangential (T m) D) ∧
        Nonempty (NormalLifts A.partition T r D) := by
  obtain ⟨C,hC,hj⟩ := uniform_jets δ N liftOrder hM
  obtain ⟨L,hL,hl⟩ := uniform_lip δ N hM
  have hm := zero_le_one.trans hM
  let D := 1+C+L+2*M+2*L^2*M
  have hT : 0 ≤ 2 * L^2 * M := by positivity
  refine ⟨D,by unfold D; linarith,?_⟩
  intro P _ n b r A T hn S
  have hu := hl P n A hn S.value S.lip
  have hd : C ≤ D := by unfold D; linarith
  have hclip (i : Fin r) (j : Fin n) (x : E3) (hx : x ∈ closedBall (0:E3) 2) :
      JetAt liftOrder C (A.partition.ψ j ∘ (S.φ i ∘ clip)) x := by
    apply (hj P n A hn (S.φ i) x (fun l => S.jets i l x hx) j).congr
    filter_upwards [clip_eq hx] with y hy
    simp only [Function.comp_apply,hy,id]
  have h₀ (x : E3) (hx : x ∈ closedBall (0:E3) 1) : clip =ᶠ[𝓝 x] id :=
    clip_eq (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hx)
  constructor
  · intro m
    have hs (j : Fin n) : ContDiff ℝ 2 (A.partition.ψ j ∘ (T m).φ) :=
      contDiff_iff_contDiffAt.mpr fun _ => A.smooth (k := 2)
        (fun l => (S.tangential m l).contDiffAt) j
    have ht := NetPartition.tangential_of_speed (U := A.partition) (S.speed m) hL hu hs
    refine ⟨hs,fun i j z hz => (ht.wedge_le i j z hz).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith) ((T m).positive z).le
  refine ⟨⟨fun i => S.φ i ∘ clip,fun i => A.near (S.φ i 0),?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun i x y => (hu i x y).trans
      (mul_le_mul_of_nonneg_right (by unfold D; linarith) dist_nonneg)
  · intro i x y
    apply (S.distortion i _ (clip_mem x) _ (clip_mem y)).trans
    apply (mul_le_mul_of_nonneg_left (clip_lip x y) hm).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith) dist_nonneg
  · intro i x hx
    rw [Function.comp_apply,(h₀ x hx).eq_of_nhds,id]
    apply A.partition.positive
    change dist _ (A.center _) < _
    apply lt_of_le_of_lt (dist_triangle _ (S.φ i 0) _)
    linarith [A.close (S.φ i 0),S.radius i x hx,A.pos]
  · exact fun i j x hx => (hclip i j x hx).smooth.of_le (by simp)
  · exact fun i j k hk x hx => ((hclip i j x hx).bound k hk).trans hd
  · intro p
    obtain ⟨i,x,hx,he⟩ := S.cover p
    exact ⟨i,x,hx,by rwa [Function.comp_apply,(h₀ x hx).eq_of_nhds,id]⟩
  · intro m z
    obtain ⟨i,x,hx,he,hb⟩ := S.boundary m z
    refine ⟨i,x,hx,by rwa [Function.comp_apply,(h₀ x hx).eq_of_nhds,id],?_⟩
    filter_upwards [hb,h₀ x hx] with y hy hy'
    rwa [Function.comp_apply,hy',id]

end NetDistances

end StationaryEnds.RiemannianAppendix.Cut
