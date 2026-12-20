module

public import StationaryEnds.RiemannianAppendix.BoundedCocycle

/-!
# Circle periods on rectifiable paths

Lifts along the unit interval compute winding by a real endpoint
difference. The variation bound survives concatenation and reversal,
so small polygonal correction loops can be tested on actual paths.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric


namespace Cut

abbrev Circle := AddCircle (1:ℝ)

variable {P : Type*} [MetricSpace P]

/-- A continuous real determination on a closed parameter interval. -/
structure Lift (p : ℝ → P) (f : P → Circle) (u : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn u (Icc a b)
  coe : ∀ t ∈ Icc a b, (u t : Circle) = f (p t)

namespace Lift

variable {p : ℝ → P} {f : P → Circle} {u v : ℝ → ℝ} {a b : ℝ}

theorem exists_lift (hp : ContinuousOn p (Icc 0 1)) (hf : Continuous f) :
    ∃ u, Lift p f u 0 1 := by
  let γ : C(↥(Icc (0:ℝ) 1), Circle) := ⟨_, (hf.comp_continuousOn hp).domRestrict⟩
  obtain ⟨e,he⟩ := QuotientAddGroup.mk_surjective (γ 0)
  obtain ⟨w,hw,-⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).exists_path_lifts γ e he.symm
  refine ⟨IccExtend zero_le_one w, (continuous_IccExtend_iff.mpr w.continuous).continuousOn,?_⟩
  intro t ht
  rw [IccExtend_of_mem _ _ ht]
  exact congrFun hw ⟨t,ht⟩

omit [MetricSpace P] in
theorem diff_eq (h : Lift p f u a b) (k : Lift p f v a b) (hab : a ≤ b) :
    u b - u a = v b - v a := by
  let : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have he : (fun t : Icc a b => u t - v t) = fun _ => u a - v a := by
    apply (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq (h.cont.sub k.cont).domRestrict
      continuous_const _ ⟨a,left_mem_Icc.mpr hab⟩ rfl
    ext t
    change ((u t - v t : ℝ) : Circle) = ((u a - v a : ℝ) : Circle)
    rw [AddCircle.coe_sub,AddCircle.coe_sub,h.coe _ t.property,k.coe _ t.property,
      h.coe _ (left_mem_Icc.mpr hab),k.coe _ (left_mem_Icc.mpr hab),sub_self,sub_self]
  have hb : u b - v b = u a - v a := congrFun he ⟨b,right_mem_Icc.mpr hab⟩
  linarith

omit [MetricSpace P] in
theorem restrict (h : Lift p f u 0 1) (ha : 0 ≤ a) (hb : b ≤ 1) : Lift p f u a b :=
  ⟨h.cont.mono (Icc_subset_Icc ha hb), fun t ht => h.coe t (Icc_subset_Icc ha hb ht)⟩

omit [MetricSpace P] in
theorem shift (h : Lift p f u 0 1) {c : ℝ} (hc : (c : Circle) = 0) :
    Lift p f (fun t => u t + c) 0 1 := by
  refine ⟨h.cont.add continuousOn_const,fun t ht => ?_⟩
  rw [AddCircle.coe_add,hc,add_zero,h.coe t ht]

omit [MetricSpace P] in
theorem integer (h : Lift p f u 0 1) (he : p 0 = p 1) :
    ∃ k : ℤ, u 1 - u 0 = k := by
  have h₀ : ((u 1 - u 0 : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_sub,h.coe _ (left_mem_Icc.mpr zero_le_one),
      h.coe _ (right_mem_Icc.mpr zero_le_one),he,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h₀
  exact ⟨k,by simpa using hk.symm⟩

end Lift

/-- Winding of a continuous map on a closed rectifiable loop. -/
def winding (f : C(P, Circle)) (γ : RectLoop P) : ℤ :=
  (Lift.integer (Lift.exists_lift γ.continuous f.continuous).choose_spec γ.closed).choose

theorem winding_eq (f : C(P, Circle)) (γ : RectLoop P) {u : ℝ → ℝ}
    (h : Lift γ.path f u 0 1) : (winding f γ : ℝ) = u 1 - u 0 := by
  let k := (Lift.exists_lift γ.continuous f.continuous).choose_spec
  exact (k.integer γ.closed).choose_spec.symm.trans (k.diff_eq h zero_le_one)

/-- A path from `x` to `y` of length at most `d` along which `f` rises by `r`. -/
def Way (f : P → Circle) (x y : P) (d r : ℝ) : Prop :=
  0 ≤ d ∧ ∃ (p : ℝ → P) (u : ℝ → ℝ), ContinuousOn p (Icc 0 1) ∧
    p 0 = x ∧ p 1 = y ∧ eVariationOn p (Icc 0 1) ≤ ENNReal.ofReal d ∧
    Lift p f u 0 1 ∧ u 1 - u 0 = r

namespace Way

variable {f : P → Circle} {x y z : P} {d d' r r' : ℝ}

theorem endpoints (h : Way f x y d r) : (r : Circle) = f y - f x := by
  obtain ⟨_,p,u,-,rfl,rfl,-,hu,rfl⟩ := h
  rw [AddCircle.coe_sub,hu.coe _ (right_mem_Icc.mpr zero_le_one),
    hu.coe _ (left_mem_Icc.mpr zero_le_one)]

theorem symm (h : Way f x y d r) : Way f y x d (-r) := by
  obtain ⟨hd,p,u,hp,rfl,rfl,hl,hu,rfl⟩ := h
  let φ := fun t : ℝ => 1 - t
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hm : MapsTo φ (Icc 0 1) (Icc 0 1) := by
    rintro t ⟨ht,ht'⟩
    constructor <;> unfold φ <;> linarith
  refine ⟨hd,p ∘ φ,u ∘ φ,hp.comp hφ.continuousOn hm,by simp [φ],by simp [φ],?_,
    ⟨hu.cont.comp hφ.continuousOn hm,fun t ht => hu.coe _ (hm ht)⟩,by simp [φ]⟩
  rw [eVariationOn.comp_eq_of_antitoneOn p φ (fun _ _ _ _ he => sub_le_sub_left he _)]
  exact (eVariationOn.mono p hm.image_subset).trans hl

private def join (p q : ℝ → P) (t : ℝ) := if t ≤ 1/2 then p (2*t) else q (2*t-1)

omit [MetricSpace P] in
private theorem join_left (p q : ℝ → P) :
    EqOn (join p q) (p ∘ fun t => 2*t) (Icc 0 (1/2)) :=
  fun _ ht => ite_eq_left ht.2

omit [MetricSpace P] in
private theorem join_right {p q : ℝ → P} (h : p 1 = q 0) :
    EqOn (join p q) (q ∘ fun t => 2*t-1) (Icc (1/2) 1) := by
  intro t ht
  unfold join
  split_ifs with h'
  · have he := h'.antisymm ht.1
    norm_num [he,h]
  · rfl

private theorem left_maps : MapsTo (fun t : ℝ => 2*t) (Icc 0 (1/2)) (Icc 0 1) := by
  rintro t ⟨ht,ht'⟩
  constructor <;> linarith

private theorem right_maps : MapsTo (fun t : ℝ => 2*t-1) (Icc (1/2) 1) (Icc 0 1) := by
  rintro t ⟨ht,ht'⟩
  constructor <;> linarith

private theorem join_cont {p q : ℝ → P} (h : p 1 = q 0) (hp : ContinuousOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1)) : ContinuousOn (join p q) (Icc 0 1) := by
  have h1 := (hp.comp (by fun_prop) left_maps).congr (join_left p q)
  have h2 := (hq.comp (by fun_prop) right_maps).congr (join_right h)
  rw [← Icc_union_Icc_eq_Icc (b := (1:ℝ)/2) (by norm_num) (by norm_num)]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private theorem join_length {p q : ℝ → P} (h : p 1 = q 0) :
    eVariationOn (join p q) (Icc 0 1) ≤
      eVariationOn p (Icc 0 1) + eVariationOn q (Icc 0 1) := by
  have he := eVariationOn.Icc_add_Icc (join p q) (a := 0) (b := 1/2) (c := 1)
    (by norm_num) (by norm_num) (mem_univ _)
  simp only [univ_inter] at he
  rw [← he,eVariationOn.congr (join_left p q),eVariationOn.congr (join_right h),
    eVariationOn.comp_eq_of_monotoneOn _ _ (fun _ _ _ _ ht => by linarith),
    eVariationOn.comp_eq_of_monotoneOn _ _ (fun _ _ _ _ ht => by linarith)]
  exact add_le_add (eVariationOn.mono p left_maps.image_subset)
    (eVariationOn.mono q right_maps.image_subset)

theorem trans (h : Way f x y d r) (k : Way f y z d' r') :
    Way f x z (d+d') (r+r') := by
  obtain ⟨hd,p,u,hp,hpx,hpy,hl,hu,hr⟩ := h
  obtain ⟨hd',q,v,hq,hqy,hqz,hl',hv,hr'⟩ := k
  have he := hpy.trans hqy.symm
  have hc : ((u 1 - v 0 : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_sub,hu.coe _ (right_mem_Icc.mpr zero_le_one),
      hv.coe _ (left_mem_Icc.mpr zero_le_one),he,sub_self]
  let w := fun t => v t + (u 1 - v 0)
  have hw : Lift q f w 0 1 := hv.shift hc
  have he' : u 1 = w 0 := by unfold w; ring
  refine ⟨add_nonneg hd hd',join p q,join u w,join_cont he hp hq,
    by norm_num [join,hpx], by norm_num [join,hqz],?_,⟨join_cont he' hu.cont hw.cont,?_⟩,?_⟩
  · rw [ENNReal.ofReal_add hd hd']
    exact (join_length he).trans (add_le_add hl hl')
  · intro t ht
    unfold join
    split_ifs with ht'
    · exact hu.coe _ (left_maps ⟨ht.1,ht'⟩)
    · exact hw.coe _ (right_maps ⟨(not_le.mp ht').le,ht.2⟩)
  · norm_num [join,w]
    linarith

theorem zero_of_short {F : C(P,Circle)} {c : ℝ} (h : Way F x x d r) (hd : d < c)
    (hshort : ∀ γ : RectLoop P, γ.length < c → winding F γ = 0) : r = 0 := by
  obtain ⟨hd₀,p,u,hp,hx,hy,hl,hu,rfl⟩ := h
  let γ : RectLoop P := ⟨p,hp,hx.trans hy.symm,ne_of_lt (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have h' : γ.length ≤ d := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hd₀)
  rw [← winding_eq F γ hu,hshort γ (h'.trans_lt hd),Int.cast_zero]


/-- Restriction and reparametrization to one arc retain the variation bound. -/
theorem of_arc {p : ℝ → P} {a b : ℝ} {u : ℝ → ℝ} (h : Lift p f u 0 1)
    (hp : ContinuousOn p (Icc 0 1)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hd : 0 ≤ d) (hl : eVariationOn p (Icc a b) ≤ ENNReal.ofReal d) :
    Way f (p a) (p b) d (u b - u a) := by
  let φ := fun t : ℝ => a + (b-a)*t
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hm : MapsTo φ (Icc 0 1) (Icc a b) := by
    rintro t ⟨ht,ht'⟩
    constructor <;> unfold φ <;> nlinarith
  have hm' := hm.mono (Subset.refl _) (Icc_subset_Icc ha hb)
  have h₁ : φ 1 = b := by unfold φ; ring
  have h₀ : φ 0 = a := by unfold φ; ring
  refine ⟨hd,p ∘ φ,u ∘ φ,hp.comp hφ.continuousOn hm',by simp [h₀],by simp [h₁],?_,
    ⟨h.cont.comp hφ.continuousOn hm',fun t ht => h.coe _ (hm' ht)⟩,by simp [h₀,h₁]⟩
  have hmono : MonotoneOn φ (Icc 0 1) :=
    fun _ _ _ _ he => add_le_add_right (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab)) _
  rw [eVariationOn.comp_eq_of_monotoneOn p φ hmono]
  exact (eVariationOn.mono p hm.image_subset).trans hl


end Way

/-- Shortest paths with respect to the length metric of the piece. -/
def HasMinimizers (P : Type*) [MetricSpace P] : Prop :=
  ∀ x y : P, ∃ p : ℝ → P, ContinuousOn p (Icc 0 1) ∧ p 0 = x ∧ p 1 = y ∧
    eVariationOn p (Icc 0 1) ≤ ENNReal.ofReal (dist x y)

theorem HasMinimizers.way (H : HasMinimizers P) (f : C(P,Circle)) (x y : P) :
    ∃ r, Way f x y (dist x y) r := by
  obtain ⟨p,hp,hx,hy,hl⟩ := H x y
  obtain ⟨u,hu⟩ := Lift.exists_lift hp f.continuous
  exact ⟨_,dist_nonneg,p,u,hp,hx,hy,hl,hu,rfl⟩

namespace RectLoop

variable (γ : RectLoop P)

/-- The mesh can control arc length, including near the endpoints. -/
theorem subdivision {d : ℝ} (hd : 0 < d) :
    ∃ (N : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t N = 1 ∧ ∀ i < N,
      0 ≤ t i ∧ t i ≤ t (i+1) ∧ t (i+1) ≤ 1 ∧
      eVariationOn γ.path (Icc (t i) (t (i+1))) ≤ ENNReal.ofReal d := by
  let G := variationOnFromTo γ.path (Icc 0 1) 0
  have h0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hg : ContinuousOn G (Icc 0 1) := fun x hx =>
    (γ.finite.continuousWithinAt_variationOnFromTo_iff h0 hx).mpr (γ.continuous x hx)
  obtain ⟨ρ,hρ,hr⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) d hd
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ρ)
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  let t := fun i : ℕ => (i:ℝ)/N
  refine ⟨N,t,by simp [t],div_self hn.ne',?_⟩
  intro i hi
  have ha : 0 ≤ t i := by unfold t; positivity
  have hab : t i ≤ t (i+1) := by unfold t; gcongr; omega
  have hb : t (i+1) ≤ 1 := by
    unfold t
    rw [div_le_iff₀ hn,one_mul]
    exact_mod_cast hi
  refine ⟨ha,hab,hb,?_⟩
  have hx : t i ∈ Icc 0 1 := ⟨ha,hab.trans hb⟩
  have hy : t (i+1) ∈ Icc 0 1 := ⟨ha.trans hab,hb⟩
  have he : dist (t (i+1)) (t i) < ρ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)]
    have h : 1/(N:ℝ) < ρ := (div_lt_iff₀ hn).mpr (by linarith [(div_lt_iff₀ hρ).mp hN])
    unfold t
    push_cast
    rw [← sub_div,add_sub_cancel_left]
    exact h
  have h := hr _ hy _ hx he
  rw [Real.dist_eq,abs_lt] at h
  have hv := variationOnFromTo.add γ.finite.locallyBoundedVariationOn h0 hx hy
  rw [variationOnFromTo.eq_of_le _ _ hab,inter_eq_self_of_subset_right
    (Icc_subset_Icc ha hb)] at hv
  have hfin := γ.finite.mono (Icc_subset_Icc ha hb)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  unfold G at h
  linarith

end RectLoop


end Cut

end StationaryEnds.RiemannianAppendix
