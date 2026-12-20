module

public import StationaryEnds.RiemannianAppendix.AnnularSelection

/-!
# Covering numbers on exterior annuli

This proves the packing and covering argument from Step 1 of Theorem 16.
The geometric inputs are patchwise normal maps off the cut locus, with
their polar change of variables and radial Riccati equations. No doubling
or packing constant is part of those inputs. The resulting count keeps
both factors of the number of patches.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


/-- A normal Jacobi area density along a minimizing segment that extends
slightly past its endpoint. Here the endpoint is at parameter `1`. -/
def JacobiRay (J : ℝ → ℝ) : Prop :=
  ∃ (b : ℝ) (a d c ρ₁ ρ₂ : ℝ → ℝ), 1 < b ∧ ∀ t ∈ Ioo 0 b,
    0 < J t ∧ HasDerivAt J ((a t + c t) * J t) t ∧
    HasDerivAt a (-(a t ^ 2 + d t ^ 2) - ρ₁ t) t ∧
    HasDerivAt c (-(d t ^ 2 + c t ^ 2) - ρ₂ t) t ∧ 0 ≤ ρ₁ t + ρ₂ t

/-- Area times the radial scaling gives at least the Euclidean volume
factor, including the full Jacobian of the contraction. -/
theorem JacobiRay.lower {J : ℝ → ℝ} (h : JacobiRay J) {l : ℝ}
    (hl : 0 < l) (hl' : l ≤ 1) : l ^ 3 ≤ l * J l / J 1 := by
  obtain ⟨b,a,d,c,ρ₁,ρ₂,hb,h⟩ := h
  have hh : ∀ t ∈ Ioo 0 b, _ := fun t ht =>
    mean_curvature_riccati (h t ht).2.2.1 (h t ht).2.2.2.1 (h t ht).2.2.2.2
  have hconc := concaveOn_sqrt_density (convex_Ioo 0 b) isOpen_Ioo
    (J := J) (H := fun t => a t + c t)
    (H' := fun t => -(a t ^ 2 + 2 * d t ^ 2 + c t ^ 2) - (ρ₁ t + ρ₂ t))
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2.1)
    (fun t ht => (hh t ht).1) (fun t ht => (hh t ht).2)
  have h1 : (1 : ℝ) ∈ Ioo 0 b := ⟨one_pos, hb⟩
  have h2 : l ∈ Ioo 0 b := ⟨hl, hl'.trans_lt hb⟩
  have ha := antitoneOn_div_sub_of_concaveOn Ioo_subset_Ioi_self
    (fun _ ht _ hs hst => ⟨hs, hst.trans_lt ht.2⟩) hconc (fun _ _ => sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ √(J 1) / (1 - 0)) (ha h2 h1 hl') 2
  change (√(J 1) / (1 - 0)) ^ 2 ≤ (√(J l) / (l - 0)) ^ 2 at hsq
  rw [sub_zero, div_one, sq_sqrt (h 1 h1).1.le, sub_zero, div_pow, sq_sqrt (h l h2).1.le,
    le_div_iff₀ (by positivity)] at hsq
  rw [le_div_iff₀ (h 1 h1).1]
  linarith [mul_le_mul_of_nonneg_left hsq hl.le]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Polar geometry for a contraction on a subset. The excluded points
may depend on the center, allowing the cut locus and the center itself.
An offset moves the origin of the radial parameter to the boundary of the
exceptional ball. The default contraction is to the center. -/
structure NormalContraction (μ : Measure X) (D : Set X) (x : X) (l : ℝ)
    (offset : ℝ := 0) where
  cut : Set X
  cut_meas : MeasurableSet cut
  cut_null : μ cut = 0
  f : X → X
  inj : InjOn f (D \ cut)
  radial : ∀ y ∈ D \ cut, dist (f y) x = l * dist y x + (1-l) * offset
  J : X → ℝ → ℝ
  ray : ∀ y ∈ D \ cut, JacobiRay (J y)
  polar : ∀ K ⊆ D \ cut, MeasurableSet K →
    MeasurableSet (f '' K) ∧ μ (f '' K) = ∫⁻ y in K, ENNReal.ofReal (l * J y l / J y 1) ∂μ

namespace NormalContraction

variable {D : Set X} {x : X} {l offset : ℝ} (C : NormalContraction μ D x l offset)

def shrink (K : Set X) : Set X := C.f '' (K \ C.cut)

theorem shrink_spec (hl : 0 < l) (hl' : l ≤ 1)
    {K : Set X} (hK : K ⊆ D) (hm : MeasurableSet K) :
    MeasurableSet (C.shrink K) ∧ ENNReal.ofReal (l ^ 3) * μ K ≤ μ (C.shrink K) := by
  have hs : K \ C.cut ⊆ D \ C.cut := sdiff_subset_sdiff hK Subset.rfl
  obtain ⟨hm', hcv⟩ := C.polar _ hs (hm.diff C.cut_meas)
  refine ⟨hm', ?_⟩
  have h := setLIntegral_mono' (μ := μ) (f := fun _ => ENNReal.ofReal (l ^ 3))
    (g := fun y => ENNReal.ofReal (l * C.J y l / C.J y 1)) (hm.diff C.cut_meas)
    (fun y hy => ENNReal.ofReal_le_ofReal ((C.ray y (hs hy)).lower hl hl'))
  rw [setLIntegral_const, measure_sdiff_null C.cut_null, ← hcv] at h
  exact h

theorem shrink_disjoint {K L : Set X} (hK : K ⊆ D) (hL : L ⊆ D) (h : Disjoint K L) :
    Disjoint (C.shrink K) (C.shrink L) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨y, ⟨hy,hy'⟩, rfl⟩ ⟨z, ⟨hz,hz'⟩, he⟩
  have hzy := C.inj (show z ∈ D \ C.cut from ⟨hL hz,hz'⟩) ⟨hK hy,hy'⟩ he
  exact Set.disjoint_left.mp h hy (hzy ▸ hz)

end NormalContraction


/-- The metric-geometric input. A radial minimizer can be stopped at any
intermediate radius. One has normal coordinates for the contraction from
`x` to points of `D` whose minimizing segments cannot reach the exceptional
ball, by the triangle inequality. -/
structure ExteriorNormals (μ : Measure X) (o : X) (r₀ : ℝ) : Prop where
  point : ∀ y : X, ∀ a ∈ Icc 0 (dist y o), ∃ z : X, dist z o = a ∧ dist y z = dist y o - a
  normal : ∀ (x : X) (D : Set X), MeasurableSet D →
    (∀ y ∈ D, dist y x < dist y o + dist x o - 2 * r₀) →
    ∀ l ∈ Ioo (0 : ℝ) 1, Nonempty (NormalContraction μ D x l)

namespace ExteriorNormals

variable [ProperSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ]
variable {δ : ℝ} {o : X} {r₀ S : ℝ} (G : ExteriorNormals μ o r₀)

include G

omit [ProperSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem double_ball (hδ' : δ ≤ 1/100) (hS : 0 < S) (hlarge : 2 * r₀ < S) {p : X} (hp : S ≤ dist p o) :
    μ (ball p (2 * (δ * S))) ≤ 8 * μ (ball p (δ * S)) := by
  obtain ⟨C⟩ := G.normal p (ball p (2 * (δ * S))) measurableSet_ball
    (fun y hy => by linarith [mem_ball.mp hy, dist_triangle p y o, dist_comm y p,
      mul_le_mul_of_nonneg_right hδ' hS.le]) (1/2)
    ⟨by norm_num, by norm_num⟩
  have hs : C.shrink (ball p (2 * (δ * S))) ⊆ ball p (δ * S) := by
    rintro _ ⟨y, hy, rfl⟩
    apply mem_ball.mpr
    rw [C.radial _ hy]
    linarith [mem_ball.mp hy.1]
  have h := (C.shrink_spec (by norm_num) (by norm_num) Subset.rfl measurableSet_ball).2.trans
    (measure_mono hs)
  have h' := mul_le_mul_right h (8 : ENNReal)
  rw [← mul_assoc, show (8 : ENNReal) * ENNReal.ofReal ((1/2)^3) = 1 by
    rw [show (8:ENNReal) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num, one_mul] at h'
  exact h'

omit [IsFiniteMeasureOnCompacts μ] [ProperSpace X] [BorelSpace X] in
/-- The fixed shortcut through a patch center keeps all the minimizing
segments away from the exceptional ball. -/
theorem patch_contract (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (c : X) (P : Set X) (hP : MeasurableSet P)
    (hshort : ∀ y ∈ P, dist y c ≤ dist y o - r₀ - 1 / 2) (x : X) (hx : x ∈ P) :
    Nonempty (NormalContraction μ P x (δ / 10)) := by
  exact G.normal x P hP
    (fun y hy => by linarith [hshort y hy, hshort x hx, dist_triangle y c x, dist_comm c x])
    _ ⟨by positivity, by linarith⟩

variable [μ.IsOpenPosMeasure]

/-- Pack measurable pieces into the doubled least-volume ball. -/
theorem patch_count (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hS : 0 < S) (hlarge : 2 * r₀ < S)
    {N : ℕ} (hN : 0 < N) (c : X) (P : Set X) (hP : MeasurableSet P)
    (hshort : ∀ y ∈ P, dist y c ≤ dist y o - r₀ - 1 / 2)
    {B : Finset X} (hB : ∀ p ∈ B, S ≤ dist p o ∧ dist p o < 2 * S)
    (hdis : (B : Set X).PairwiseDisjoint (fun p => ball p (δ * S)))
    (hheavy : ∀ p ∈ B, μ (ball p (δ * S)) ≤ N * μ (ball p (δ * S) ∩ P)) :
    (B.card : ℝ) ≤ 8 / ((δ / 10) ^ 3 / N) := by
  rcases B.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨p,hp,hmin⟩ := B.exists_min_image (fun q => μ (ball q (δ * S))) h
  let m := μ (ball p (δ * S))
  have hm : 0 < m := measure_ball_pos μ p (by positivity)
  have hfin : m ≠ ⊤ := measure_ball_lt_top.ne
  have hnon : (ball p (δ * S) ∩ P).Nonempty := by
    by_contra! hemp
    have h1 := hheavy p hp
    rw [hemp, measure_empty, mul_zero] at h1
    exact hm.not_ge h1
  obtain ⟨x,hxp,hx⟩ := hnon
  obtain ⟨C⟩ := G.patch_contract hδ hδ' c P hP hshort x hx
  let E := fun q => C.shrink (ball q (δ * S) ∩ P)
  have hcontract := fun q => C.shrink_spec (by positivity) (by linarith)
    (inter_subset_right (s := ball q (δ * S)) (t := P)) (measurableSet_ball.inter hP)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  refine covering_count_le hm.ne' hfin (by positivity) (E := E)
    (fun q _ => (hcontract q).1) ?_ ?_ ?_ (G.double_ball hδ' hS hlarge (hB p hp).1)
  · intro q hq y hy hne
    exact C.shrink_disjoint inter_subset_right inter_subset_right
      ((hdis hq hy hne).mono inter_subset_left inter_subset_left)
  · intro q hq
    rintro _ ⟨y,hy,rfl⟩
    have hsmall : dist y x < 5 * S := by
      linarith [(hB p hp).2, (hB q hq).2, mem_ball.mp hxp, mem_ball.mp hy.1.1,
        mul_le_mul_of_nonneg_right hδ' hS.le, dist_triangle y q o, dist_triangle x p o, dist_triangle_right y x o]
    apply mem_ball.mpr
    have hr := C.radial y ⟨hy.1.2,hy.2⟩
    linarith [dist_triangle (C.f y) x p, mem_ball.mp hxp,
      mul_lt_mul_of_pos_left hsmall hδ, mul_pos hδ hS]
  · intro q hq
    refine le_trans ?_ (hcontract q).2
    rw [ENNReal.ofReal_div_of_pos hN', ENNReal.ofReal_natCast, ← ENNReal.mul_div_right_comm,
      ENNReal.div_le_iff' (by exact_mod_cast hN.ne') (by finiteness), mul_left_comm]
    exact mul_le_mul_right ((hmin q hq).trans (hheavy q hq)) _

/-- A covering of the fixed sphere at radius `r₀ + 1` gives a uniform
packing bound at every large radius. Doubling and the estimate per patch
are derived above from the normal Jacobi densities. -/
theorem packing_count (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hS : 0 < S) (hlarge : 2 * (r₀ + 1) < S) (hr : 0 ≤ r₀)
    {A : Finset X} (hne : A.Nonempty)
    (hA : sphere o (r₀ + 1) ⊆ ⋃ c ∈ A, ball c (1/2))
    {B : Finset X} (hB : ∀ p ∈ B, S ≤ dist p o ∧ dist p o < 2 * S)
    (hdis : (B : Set X).PairwiseDisjoint (fun p => ball p (δ * S))) :
    B.card ≤ A.card * ⌈(8:ℝ) / ((δ / 10) ^ 3 / A.card)⌉₊ := by
  classical
  let P := fun c => {y : X | dist y c ≤ dist y o - r₀ - 1 / 2}
  let T := fun c => B.filter (fun p =>
    μ (ball p (δ * S)) ≤ A.card * μ (ball p (δ * S) ∩ P c))
  have hcov : B ⊆ A.biUnion T := by
    intro p hp
    have hs : ball p (δ * S) ⊆ ⋃ c ∈ A, (ball p (δ * S) ∩ P c) := by
      intro y hy
      obtain ⟨z,hz,hzy⟩ := G.point y (r₀ + 1) ⟨by linarith, by
        linarith [mem_ball.mp hy, (hB p hp).1, dist_triangle p y o, dist_comm y p,
          mul_le_mul_of_nonneg_right hδ' hS.le]⟩
      obtain ⟨c,hc⟩ := mem_iUnion.mp (hA (mem_sphere.mpr hz))
      obtain ⟨hc',hzc⟩ := mem_iUnion.mp hc
      exact mem_iUnion₂.mpr ⟨c,hc',hy,by
        change dist y c ≤ dist y o - r₀ - 1 / 2
        linarith [mem_ball.mp hzc, dist_triangle y z c]⟩
    obtain ⟨c,hc,hh⟩ := heavy_ball_exists (μ := μ)
      (B := fun c => ball p (δ * S) ∩ P c) hne hs
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hp,hh⟩⟩
  refine ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans ?_
  rw [← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro c _
  have hp : MeasurableSet (P c) := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hsub : T c ⊆ B := Finset.filter_subset _ _
  have hbound := G.patch_count hδ hδ' hS (by linarith) (Finset.card_pos.mpr hne) c (P c) hp
    (fun _ h => h) (B := T c) (fun p h => hB p (hsub h))
    (hdis.subset hsub) (fun _ h => (Finset.mem_filter.mp h).2)
  exact Nat.cast_le.mp (hbound.trans (Nat.le_ceil _))


variable [NoncompactSpace X]

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
/-- Unboundedness and a stopped minimizing segment supply a point at any
positive radius. -/
theorem point_at (a : ℝ) (ha : 0 ≤ a) : ∃ x : X, dist x o = a := by
  obtain ⟨y,hy⟩ := ((tendsto_dist_right_cocompact_atTop o).eventually
    (eventually_ge_atTop a)).exists
  obtain ⟨x,hx,_⟩ := G.point y a ⟨ha,hy⟩
  exact ⟨x,hx⟩

/-- **Step 1, shell covering.** Choose a maximal finite family of disjoint
small balls. The factor from assignment to patches occurs once in the
per-patch bound and once in summing those bounds. -/
theorem shell_cover_at (hr : 0 ≤ r₀) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ S : ℝ in atTop, ∃ B : Finset X, B.Nonempty ∧ B.card ≤ N ∧
      ball o (2 * S) \ ball o S ⊆ ⋃ p ∈ B, ball p (a * S) ∧
      ∀ p ∈ B, S ≤ dist p o ∧ dist p o < 2 * S := by
  classical
  let δ := min (a/2) (1 / 100)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/100 := min_le_right _ _
  have ha' : 2 * δ ≤ a := by linarith [show δ ≤ a/2 from min_le_left _ _]
  obtain ⟨b, _, hb, hcov⟩ := (isCompact_distSphere o (r₀ + 1)).finite_cover_balls
    (by norm_num : 0 < (1:ℝ) / 2)
  let A := hb.toFinset
  have hA : sphere o (r₀ + 1) ⊆ ⋃ c ∈ A, ball c (1/2) := by simpa [A, Metric.sphere] using hcov
  obtain ⟨x,hx⟩ := G.point_at (r₀ + 1) (by linarith)
  obtain ⟨c,hc,_⟩ := mem_iUnion₂.mp (hA (mem_sphere.mpr hx))
  have hne : A.Nonempty := ⟨c,hc⟩
  let N := A.card * ⌈(8:ℝ) / ((δ/10) ^ 3 / A.card)⌉₊
  have hN : 0 < N := by
    have hcard := Finset.card_pos.mpr hne
    unfold N
    positivity
  refine ⟨N,hN,?_⟩
  filter_upwards [eventually_gt_atTop (2 * (r₀ + 1))] with S hlarge
  have hS : 0 < S := by linarith
  let P := fun n : ℕ => ∃ B : Finset X, B.card = n ∧
    (∀ p ∈ B, S ≤ dist p o ∧ dist p o < 2 * S) ∧
    (B : Set X).PairwiseDisjoint (fun p => ball p (δ * S))
  obtain ⟨y,hy⟩ := G.point_at S hS.le
  have h1 : P 1 := by
    refine ⟨{y}, by simp, ?_, by simp⟩
    intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact ⟨hy.ge, by linarith⟩
  obtain ⟨B,hcard,hB,hdis⟩ := Nat.findGreatest_spec (P := P) hN h1
  refine ⟨B,Finset.card_pos.mp (by rw [hcard]; exact Nat.le_findGreatest hN h1),
    G.packing_count hδ hδ' hS hlarge hr hne hA hB hdis,?_,hB⟩
  · rintro p ⟨hp,hp'⟩
    by_contra hn
    have hdist : ∀ q ∈ B, a * S ≤ dist p q := by
      intro q hq
      exact le_of_not_gt fun h => hn (mem_iUnion₂.mpr ⟨q,hq,mem_ball.mpr h⟩)
    have hpn : p ∉ B := fun h => by linarith [hdist p h, dist_self p, mul_pos ha hS]
    have hdis' : ((insert p B : Finset X) : Set X).PairwiseDisjoint
        (fun q => ball q (δ * S)) := by
      rw [Finset.coe_insert]
      refine hdis.insert (fun q hq _ => Set.disjoint_left.mpr ?_)
      intro z hz hz'
      linarith [mem_ball.mp hz, mem_ball.mp hz', hdist q hq, dist_triangle_left p q z,
        mul_le_mul_of_nonneg_right ha' hS.le]
    have hB' : ∀ q ∈ insert p B, S ≤ dist q o ∧ dist q o < 2 * S := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | h
      · exact ⟨le_of_not_gt (fun h => hp' (mem_ball.mpr h)), mem_ball.mp hp⟩
      · exact hB q h
    have hmax := Nat.le_findGreatest (P := P)
      (G.packing_count hδ hδ' hS hlarge hr hne hA hB' hdis') ⟨_,rfl,hB',hdis'⟩
    rw [Finset.card_insert_of_notMem hpn, hcard] at hmax
    exact Nat.not_succ_le_self _ hmax

theorem shell_cover (hr : 0 ≤ r₀) : ∃ N : ℕ, 0 < N ∧ ShellCover o N := by
  obtain ⟨N,hN,h⟩ := G.shell_cover_at hr (a := 1/40) (by norm_num)
  refine ⟨N,hN,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with S hS hS'
  obtain ⟨B,hB,hcard,hcov,hmem⟩ := hS
  rw [show 1 / 40 * S = S / 40 by ring] at hcov
  refine ⟨B,hB,hcard,hcov,fun p hp => ?_⟩
  exact ⟨p, ⟨mem_ball.mpr (hmem p hp).2, fun h => (hmem p hp).1.not_gt (mem_ball.mp h)⟩,
    mem_ball_self (by positivity)⟩

end ExteriorNormals

end StationaryEnds.RiemannianAppendix
