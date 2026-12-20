module

public import StationaryEnds.RiemannianAppendix.NormalSheet

/-!
# Uniform rejoining in a normal sheet

Among sufficiently many changes of sheet, two agree to prescribed
accuracy on a fixed finite net. The Lipschitz bound makes their
difference small throughout the coordinate ball. Projecting the chord
between their values gives a short loop with one common multiplier.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.NormalSheet

open Set Filter Topology Metric
open scoped NNReal

theorem grid (r : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ (m : ℕ) (v : Fin m → E3), (∀ i, ‖v i‖ ≤ r) ∧
      ∀ z : E3, ‖z‖ ≤ r → ∃ i, dist z (v i) < a := by
  classical
  obtain ⟨B,hB,hf,hcover⟩ := (isCompact_closedBall (0:E3) r).finite_cover_balls ha
  let _ : Fintype B := hf.fintype
  let e := Fintype.equivFin B
  refine ⟨Fintype.card B,fun i => (e.symm i : E3),fun i => ?_,fun z hz => ?_⟩
  · simpa only [mem_closedBall,dist_zero_right] using hB (e.symm i).property
  obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp (hcover (by simpa using hz))
  exact ⟨e ⟨x,hx⟩,by simpa using mem_ball.mp hd⟩

theorem close_pair {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ T : Fin (N+1) → E3 → E3, (∀ i, LipschitzWith 4 (T i)) →
      (∀ i z, ‖z‖ ≤ 1/10 → ‖T i z‖ ≤ 1/2) →
      ∃ i j, i < j ∧ ∀ z, ‖z‖ ≤ 1/10 → dist (T j z) (T i z) ≤ ε := by
  obtain ⟨m,v,hv,hg⟩ := grid (1/10) (show 0 < ε/10 by positivity)
  obtain ⟨n,w,_,hf⟩ := grid (1/2) (show 0 < ε/10 by positivity)
  refine ⟨n^m,fun T hl hb => ?_⟩
  choose I hI using fun i k => hf (T i (v k)) (hb i _ (hv k))
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega)
  have h (z : E3) (hz : ‖z‖ ≤ 1/10) : dist (T j z) (T i z) ≤ ε := by
    obtain ⟨k,hk⟩ := hg z hz
    have hi := (hl i).dist_le_mul z (v k)
    have hj := (hl j).dist_le_mul z (v k)
    norm_num at hi hj
    have hi' := hI i k
    rw [he] at hi'
    linarith [dist_triangle_right (T j z) (T i z) (w (I j k)),
      dist_triangle (T j z) (T j (v k)) (w (I j k)),
      dist_triangle (T i z) (T i (v k)) (w (I j k)),hI j k]
  rcases lt_or_gt_of_ne hij with ht|ht
  · exact ⟨i,j,ht,h⟩
  exact ⟨j,i,ht,fun z hz => (dist_comm _ _).trans_le (h z hz)⟩

variable {P : Type} [MetricSpace P] {K : ℝ} {p : P} (B : NormalSheet P K p)

theorem chord (hK : 0 < K) {a b : E3} (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2)
    (he : B.proj a = B.proj b) :
    ∃ γ : RectLoop P, γ.path 0 = B.proj a ∧ γ.length ≤ K * dist b a ∧
      ∀ f : C(P,Circle), (winding f γ : ℝ) = B.angle f b - B.angle f a := by
  let u := AffineMap.lineMap a b (k := ℝ)
  have hc : Continuous u := by
    change Continuous fun t => (AffineMap.lineMap a b) t
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖u t‖ ≤ 1/2 := by
    have he := (convex_closedBall (0:E3) (1/2)).lineMap_mem (x := a) (y := b)
      (by simpa using ha) (by simpa using hb) ht
    simpa only [mem_closedBall,dist_zero_right] using he
  have hu : MapsTo u (Icc 0 1) (ball (0:E3) 1) := by
    intro t ht
    rw [mem_ball,dist_zero_right]
    linarith [hm t ht]
  have hdist (s t : ℝ) (hst : s ≤ t) :
      dist (u t) (u s) = (t-s) * dist b a := by
    unfold u
    rw [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',dist_add_right,
      dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst),
      dist_eq_norm]
  have hv : eVariationOn (B.proj ∘ u) (Icc 0 1) ≤ ENNReal.ofReal (K * dist b a) := by
    have h := variation_bound (p := B.proj ∘ u) (u := fun t => K * (t * dist b a))
      (fun s hs t ht hst => by
        have hle := B.lip.dist_le_mul _ (hu ht) _ (hu hs)
        rw [hdist _ _ hst,Real.coe_toNNReal _ hK.le] at hle
        simp only [Function.comp_apply]
        linarith)
    simpa using h
  let γ : RectLoop P := ⟨B.proj ∘ u,B.lip.continuousOn.comp hc.continuousOn hu,
    by simpa [u] using he,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv⟩
  refine ⟨γ,by simp [γ,u],?_,fun f => ?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hf : Lift γ.path f (B.angle f ∘ u) 0 1 :=
    ⟨((B.angle_cont f).comp hc).continuousOn,fun t ht => B.angle_eq f (hm t ht)⟩
  rw [winding_eq f γ hf]
  simp [u]

theorem rejoin (hK : 0 < K) {c : ℝ} (hc : 0 < c) :
    ∃ δ > (0:ℝ), ∀ {P : Type} [MetricSpace P] {p : P}, NormalSheet P K p →
      ∀ γ : RectLoop P, γ.path 0 = p → γ.length ≤ δ →
        ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) * δ ≤ c ∧ ∀ q, dist q p < 1/K →
          ∃ β : RectLoop P, β.path 0 = q ∧ β.length ≤ c ∧
            ∀ f : C(P,Circle), winding f β = (k:ℤ) * winding f γ := by
  obtain ⟨N,hN⟩ := close_pair (show 0 < c/K by positivity)
  let δ := min (c/(N+1)) (1/(20*(N+1)*K))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro P _ p B γ hp hshort
  have hm (i : Fin (N+1)) : (i.val:ℝ) ≤ N+1 := by exact_mod_cast i.isLt.le
  have hsmall (i : Fin (N+1)) : (i.val:ℝ) * (K * γ.length) < 1/10 := by
    have h₁ : δ ≤ 1/(20*(N+1)*K) := min_le_right _ _
    have h₂ : (i.val:ℝ) * (K * γ.length) ≤ (N+1) * (K * δ) := by
      gcongr
      · exact mul_nonneg hK.le γ.length_nonneg
      exact hm i
    linarith [(le_div_iff₀ (by positivity)).mp h₁]
  choose T hl ht using fun i => B.move γ hK hp (hsmall i)
  obtain ⟨i,j,hij,hclose⟩ := hN T hl (fun i z hz => (ht i z hz).1)
  have hlt : i.val < j.val := hij
  refine ⟨j.val-i.val,by omega,?_,fun q hq => ?_⟩
  · have h₁ : δ ≤ c/(N+1) := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hm j))
      hδ.le).trans (by linarith [(le_div_iff₀ (by positivity)).mp h₁])
  obtain ⟨z,hz,hproj⟩ := B.cover q hq
  obtain ⟨hi,he,hf⟩ := ht i z hz
  obtain ⟨hj,he',hf'⟩ := ht j z hz
  obtain ⟨β,hβ,hb,hw⟩ := B.chord hK hi hj (he.trans he'.symm)
  refine ⟨β,hβ.trans (he.trans hproj),hb.trans ((le_div_iff₀' hK).mp (hclose z hz)),fun f => ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [hw,Int.cast_mul,Int.cast_natCast,Nat.cast_sub hlt.le]
  linarith [hf f,hf' f]

end StationaryEnds.RiemannianAppendix.Cut.NormalSheet
