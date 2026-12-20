module

public import StationaryEnds.RiemannianAppendix.SheetRejoin

/-!
# Propagation through a bounded intrinsic region

Rejoining extends simultaneous representatives to a neighborhood.
Repeat the old representatives by the very same integer to retain a
common period vector. A finite grid in the fixed coordinate ball and
a diameter bound control the number of extensions independently of
the piece and its volume.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.SheetAtlas

open Set Filter Topology Metric
open scoped NNReal

variable {P : Type} [MetricSpace P] {K c r : ℝ}

theorem iterate (γ : RectLoop P) {k : ℕ} (hk : 1 ≤ k) :
    ∃ β : RectLoop P, β.path 0 = γ.path 0 ∧ β.length ≤ (k:ℝ) * γ.length ∧
      ∀ f : C(P,Circle), winding f β = (k:ℤ) * winding f γ := by
  let A := fun (j : ℕ) (z : Plane) => if j < k then γ.path z.2 else γ.path 0
  have hc (j : ℕ) (_ : j ≤ k) : ContinuousOn (A j) square := by
    unfold A
    by_cases h : j < k
    · simp only [h,ite_true]
      exact γ.continuous.comp continuousOn_snd (fun _ hz => (square_mem.mp hz).2)
    simp only [h,ite_false]
    exact continuousOn_const
  have hs (j : ℕ) (_ : j < k) (t : ℝ) (_ : t ∈ Icc 0 1) : A j (t,1) = A (j+1) (t,0) := by
    simp [A,γ.closed]
  have he (t : ℝ) (_ : t ∈ Icc 0 1) : A 0 (t,0) = A k (t,1) := by simp [A]
  let R : Cylinder.Ribbons P k := ⟨A,hc,hs,he⟩
  obtain ⟨C,hC⟩ := R.glue
  have fit : ∀ j ≤ k, ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
      C.H (t,Cylinder.slot k j a) = A j (t,a) := hC
  have hit : C.Iterates γ k := by
    constructor
    · intro j hj t ht
      rw [Cylinder.bottom,fit _ hj.le _ (left_mem_Icc.mpr zero_le_one) _ ht]
      simp [A,hj]
    intro t ht
    rw [Cylinder.bottom,fit _ le_rfl _ (left_mem_Icc.mpr zero_le_one) _ ht]
    simp [A]
  let L := fun j => if j < k then γ.length else 0
  have hl (j : ℕ) (_ : j ≤ k) : 0 ≤ L j := by
    unfold L
    split_ifs
    · exact γ.length_nonneg
    exact le_rfl
  have hb (j : ℕ) (_ : j ≤ k) :
      eVariationOn (fun s => A j (1,s)) (Icc 0 1) ≤ ENNReal.ofReal (L j) := by
    by_cases h : j < k
    · simp only [A,h,ite_true,L,RectLoop.length,ENNReal.ofReal_toReal γ.finite]
      exact le_rfl
    simpa [A,L,h] using variation_bound (p := fun _ => γ.path 0) (u := fun _ => 0)
      (fun _ _ _ _ _ => by simp)
  have hv := R.variation hC hl hb
  have hL : ∑ j ∈ Finset.range (k+1), L j = (k:ℝ) * γ.length := by
    rw [Finset.sum_range_succ]
    have hm : ∑ j ∈ Finset.range k, L j = ∑ _j ∈ Finset.range k, γ.length :=
      Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_range.mp hj))
    rw [hm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    simp [L]
  rw [hL] at hv
  let β : RectLoop P := ⟨C.top,C.top_cont,C.closed _ (right_mem_Icc.mpr zero_le_one),
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv⟩
  refine ⟨β,?_,?_,hit.top_winding (β := β) rfl⟩
  · have h := fit 0 (Nat.zero_le k) 1 (right_mem_Icc.mpr zero_le_one) 0
      (left_mem_Icc.mpr zero_le_one)
    rw [Cylinder.slot_zero,Cylinder.time_zero] at h
    simpa [A,β,Cylinder.top] using h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) γ.length_nonneg))

def Represents (γ : RectLoop P) (S : Set P) (c : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ q ∈ S, ∃ β : RectLoop P, β.path 0 = q ∧ β.length ≤ c ∧
    ∀ f : C(P,Circle), winding f β = (k:ℤ) * winding f γ

theorem Represents.mono {γ : RectLoop P} {S T : Set P}
    (h : Represents γ S c) (ht : T ⊆ S) : Represents γ T c := by
  obtain ⟨k,hk,hh⟩ := h
  exact ⟨k,hk,fun q hq => hh q (ht hq)⟩

def Grows (K r : ℝ) : Prop :=
  ∀ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ {P : Type} [MetricSpace P] [CompactSpace P],
    Intrinsic P → SheetAtlas P K → ∀ (γ : RectLoop P) (S : Set P), Represents γ S δ →
    ∀ p ∈ S, Represents γ (S ∪ closedBall p r) c

theorem local_growth (hK : 0 < K) : Grows K (3*(1/(4*K))) := by
  intro c hc
  obtain ⟨δ,hδ,h⟩ := NormalSheet.rejoin hK hc
  refine ⟨δ,hδ,?_⟩
  intro P _ _ _ A γ S hS p hp
  obtain ⟨l,hl,hs⟩ := hS
  obtain ⟨α,ha,hb,hw⟩ := hs p hp
  obtain ⟨k,hk,he,hh⟩ := h (A.sheets p) α ha hb
  refine ⟨k*l,Nat.mul_pos hk hl,?_⟩
  rintro q (hq|hq)
  · obtain ⟨β,hβ,hβ',hω⟩ := hs q hq
    obtain ⟨θ,hθ,hθ',ht⟩ := iterate β hk
    refine ⟨θ,hθ.trans hβ,hθ'.trans ((mul_le_mul_of_nonneg_left hβ' (by positivity)).trans he),
      fun f => ?_⟩
    rw [ht,hω,Nat.cast_mul,mul_assoc]
  have hr : 3*(1/(4*K)) < 1/K := by field_simp; norm_num
  obtain ⟨β,hβ,hβ',hω⟩ := hh q ((mem_closedBall.mp hq).trans_lt hr)
  refine ⟨β,hβ,hβ',fun f => ?_⟩
  rw [hω,hw,Nat.cast_mul,mul_assoc]

theorem Grows.many (h : Grows K r) (n : ℕ) :
    ∀ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ {P : Type} [MetricSpace P] [CompactSpace P],
      Intrinsic P → SheetAtlas P K → ∀ (γ : RectLoop P) (S : Set P), Represents γ S δ →
      ∀ z : Fin n → P, (∀ i, z i ∈ S) → Represents γ (S ∪ ⋃ i, closedBall (z i) r) c := by
  induction n with
  | zero =>
    intro c hc
    refine ⟨c,hc,?_⟩
    intro P _ _ _ _ γ S hS z _
    simpa using hS
  | succ n ih =>
    intro c hc
    obtain ⟨ε,hε,hm⟩ := ih c hc
    obtain ⟨δ,hδ,h'⟩ := h ε hε
    refine ⟨δ,hδ,?_⟩
    intro P _ _ hi A γ S hS z hz
    have hs := h' hi A γ S hS (z 0) (hz 0)
    have hg := hm hi A γ _ hs (fun i => z i.succ) (fun i => Or.inl (hz _))
    apply hg.mono
    rintro q (hq|hq)
    · exact Or.inl (Or.inl hq)
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hq
    cases i using Fin.cases with
    | zero => exact Or.inl (Or.inr hi')
    | succ i => exact Or.inr (mem_iUnion.mpr ⟨i,hi'⟩)

theorem local_net (hK : 0 < K) :
    ∃ m : ℕ, ∀ {P : Type} [MetricSpace P] {p : P}, NormalSheet P K p →
      ∃ z : Fin m → P, (∀ i, dist (z i) p ≤ 3*(1/(4*K))) ∧
        ∀ y : P, dist y p ≤ 2*(1/(4*K)) → ∃ i, dist y (z i) ≤ 1/(4*K) := by
  classical
  let d := 1/(4*K)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨m,v,hv,hg⟩ := NormalSheet.grid (1/10) (show 0 < d/K by positivity)
  refine ⟨m,?_⟩
  intro P _ p B
  let z := fun i => if dist (B.proj (v i)) p ≤ 3*d then B.proj (v i) else p
  refine ⟨z,?_,fun y hy => ?_⟩
  · intro i
    change dist (z i) p ≤ 3*d
    unfold z
    split_ifs with h
    · exact h
    rw [dist_self]
    positivity
  have hr : 2*d < 1/K := by unfold d; field_simp; norm_num
  obtain ⟨u,hu,rfl⟩ := B.cover y (hy.trans_lt hr)
  obtain ⟨i,hi⟩ := hg u hu
  have hm (w : E3) (hw : ‖w‖ ≤ 1/10) : w ∈ ball (0:E3) 1 := by
    rw [mem_ball,dist_zero_right]
    linarith
  have h := B.lip.dist_le_mul _ (hm u hu) _ (hm _ (hv i))
  rw [Real.coe_toNNReal _ hK.le] at h
  have hlt := h.trans_lt ((lt_div_iff₀' hK).mp hi)
  have he : dist (B.proj (v i)) p ≤ 3*d := by
    change dist (B.proj u) p ≤ 2*d at hy
    linarith [dist_triangle_left (B.proj (v i)) p (B.proj u)]
  exact ⟨i,by rw [show z i = B.proj (v i) from ite_eq_left he]; exact hlt.le⟩

theorem midpoint [CompactSpace P] (hi : Intrinsic P) {x y : P} {a : ℝ}
    (ha : 0 < a) (h : a < dist x y) :
    ∃ z : P, dist z x ≤ a ∧ dist y z ≤ dist x y - a := by
  obtain ⟨q,hx,hy,hq⟩ := hi.geodesic x y
  let t := a / dist x y
  have hd := ha.trans h
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; positivity,(div_le_one hd).mpr h.le⟩
  have h₁ := hq t ht 0 (left_mem_Icc.mpr zero_le_one)
  have h₂ := hq 1 (right_mem_Icc.mpr zero_le_one) t ht
  rw [hx,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at h₁
  rw [hy,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h₂
  have he : dist x y * t = a := by unfold t; field_simp
  exact ⟨q t,h₁.trans_eq he,by linarith⟩

theorem growth (hK : 0 < K) (n : ℕ) : Grows K ((n:ℝ)*(1/(4*K))) := by
  let d := 1/(4*K)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨m,hm⟩ := local_net hK
  induction n with
  | zero =>
    intro c hc
    refine ⟨c,hc,?_⟩
    intro P _ _ _ _ γ S hS p hp
    apply hS.mono
    rintro q (hq|hq)
    · exact hq
    have h : q = p := dist_le_zero.mp (by simpa using mem_closedBall.mp hq)
    rwa [h]
  | succ n ih =>
    intro c hc
    obtain ⟨ε,hε,hg⟩ := ih.many m c hc
    obtain ⟨δ,hδ,h⟩ := local_growth hK ε hε
    refine ⟨δ,hδ,?_⟩
    intro P _ _ hi A γ S hS p hp
    obtain ⟨z,hz,hz'⟩ := hm (A.sheets p)
    have hs := h hi A γ S hS p hp
    apply (hg hi A γ _ hs z (fun i => Or.inr (mem_closedBall.mpr (hz i)))).mono
    rintro q (hq|hq)
    · exact Or.inl (Or.inl hq)
    by_cases hq' : dist p q ≤ 2*d
    · exact Or.inl (Or.inr (mem_closedBall.mpr (by rw [dist_comm]; change _ ≤ 3*d; linarith)))
    obtain ⟨y,hy,hy'⟩ := midpoint hi (by positivity) (not_le.mp hq')
    obtain ⟨i,hi'⟩ := hz' y hy
    refine Or.inr (mem_iUnion.mpr ⟨i,mem_closedBall.mpr ?_⟩)
    have hdist := mem_closedBall.mp hq
    rw [Nat.cast_succ,dist_comm] at hdist
    change dist p q ≤ ((n:ℝ)+1)*d at hdist
    change dist y (z i) ≤ d at hi'
    change _ ≤ (n:ℝ)*d
    linarith [dist_triangle q y (z i)]

theorem rejoin (hK : 0 < K) (hc : 0 < c) :
    ∃ δ > (0:ℝ), ∀ {P : Type} [MetricSpace P] [CompactSpace P], HasMinimizers P →
      SheetAtlas P K → ∀ γ : RectLoop P, γ.length ≤ δ →
      ∃ k : ℕ, 1 ≤ k ∧ ∀ q : P, ∃ β : RectLoop P, β.path 0 = q ∧ β.length ≤ c ∧
        ∀ f : C(P,Circle), winding f β = (k:ℤ) * winding f γ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (K / (1/(4*K)))
  obtain ⟨δ,hδ,h⟩ := growth hK n c hc
  refine ⟨δ,hδ,?_⟩
  intro P _ _ hm A γ hsmall
  have hi : Intrinsic P := by
    intro x y ε hε
    obtain ⟨q,hq,hx,hy,hh⟩ := hm x y
    exact ⟨q,hq,hx,hy,hh.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hs : Represents γ {γ.path 0} δ := by
    refine ⟨1,le_rfl,?_⟩
    rintro q rfl
    exact ⟨γ,rfl,hsmall,fun f => by simp⟩
  obtain ⟨k,hk,hh⟩ := h hi A γ _ hs _ (mem_singleton _)
  exact ⟨k,hk,fun q => hh q (Or.inr (mem_closedBall.mpr
    ((A.diameter q _).trans ((div_lt_iff₀ (by positivity)).mp hn).le)))⟩

end StationaryEnds.RiemannianAppendix.Cut.SheetAtlas
