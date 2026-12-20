module

public import StationaryEnds.RiemannianAppendix.CompactLength

/-!
# Intrinsic length by unit-speed traces

Admissible paths run on the real line with speed at most one.
The infimum of their travel times is the physical inner distance.
Concatenation requires neither a choice of subdivision nor positivity
of the individual travel times.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] {S : Set X}
variable {x y z : X} {a b : ℝ}

def UnitTrace (S : Set X) (x y : X) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ p : ℝ → X, (∀ t, p t ∈ S) ∧ p 0 = x ∧ p a = y ∧
    ∀ s t, dist (p s) (p t) ≤ |s-t|

namespace UnitTrace

theorem refl (hx : x ∈ S) : UnitTrace S x x 0 :=
  ⟨le_rfl,fun _ => x,fun _ => hx,rfl,rfl,fun _ _ => by rw [dist_self]; exact abs_nonneg _⟩

theorem lower (h : UnitTrace S x y a) : dist x y ≤ a := by
  obtain ⟨ha,p,_,rfl,rfl,hp⟩ := h
  simpa [abs_of_nonneg ha] using hp 0 a

theorem rev (h : UnitTrace S x y a) : UnitTrace S y x a := by
  obtain ⟨ha,p,hs,rfl,rfl,hp⟩ := h
  refine ⟨ha,fun t => p (a-t),fun _ => hs _,by simp,by simp,fun s t => ?_⟩
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm t s] using hp (a-s) (a-t)

theorem add (h : UnitTrace S x y a) (k : UnitTrace S y z b) : UnitTrace S x z (a+b) := by
  obtain ⟨ha,p,hs,rfl,rfl,hp⟩ := h
  obtain ⟨hb,q,ht,he,rfl,hq⟩ := k
  let r (t : ℝ) := if t ≤ a then p t else q (t-a)
  have hr (t : ℝ) (h : a ≤ t) : r t = q (t-a) := by
    rcases h.eq_or_lt with h|h
    · simp [r,← h,he]
    simp [r,h.not_ge]
  refine ⟨add_nonneg ha hb,r,fun t => ?_,by simp [r,ha],?_,fun s t => ?_⟩
  · unfold r
    split <;> first | exact hs _ | exact ht _
  · rw [hr _ (le_add_of_nonneg_right hb),add_sub_cancel_left]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm,abs_sub_comm]
    exact this _ _ (le_of_not_ge hst)
  rcases le_total t a with h|h
  · simpa [r,h,hst.trans h] using hp s t
  rw [hr _ h]
  rcases le_total a s with h'|h'
  · rw [hr _ h']
    simpa only [sub_sub_sub_cancel_right] using hq (s-a) (t-a)
  rw [show r s = p s from ite_eq_left h']
  have hh := hq 0 (t-a)
  rw [he,zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr h)] at hh
  have hh' := hp s a
  rw [abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr h')] at hh'
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
  linarith [dist_triangle (p s) (p a) (q (t-a))]

theorem subpath {p : ℝ → X} (hs : ∀ t, p t ∈ S)
    (hp : ∀ s t, dist (p s) (p t) ≤ |s-t|) (s t : ℝ) : UnitTrace S (p s) (p t) |s-t| := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact (this _ _ (le_of_not_ge h)).rev
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  refine ⟨sub_nonneg.mpr h,fun u => p (u+s),fun _ => hs _,by simp,by simp,fun u v => ?_⟩
  simpa only [add_sub_add_right_eq_sub] using hp (u+s) (v+s)

theorem of_path {p : ℝ → X} (hs : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ S)
    (hp : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (p s) (p t) ≤ a * |s-t|) :
    UnitTrace S (p 0) (p 1) a := by
  have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have he : dist (p 0) (p 1) ≤ a := by simpa using hp _ h₀ _ h₁
  have ha := dist_nonneg.trans he
  rcases ha.eq_or_lt with h|h
  · rw [← h] at he ⊢
    rw [dist_le_zero.mp he]
    exact refl (hs _ h₁)
  let c (t : ℝ) := projIcc 0 1 zero_le_one (t/a)
  refine ⟨ha,fun t => p (c t),fun t => hs _ (c t).property,?_,?_,fun u v => ?_⟩
  · simp [c,projIcc]
  · simp [c,projIcc,h.ne']
  have hh := (LipschitzWith.projIcc (show (0:ℝ) ≤ 1 from zero_le_one)).dist_le_mul (u/a) (v/a)
  change dist (c u).val (c v).val ≤ _ at hh
  rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos h,NNReal.coe_one,one_mul] at hh
  exact (hp _ (c u).property _ (c v).property).trans ((le_div_iff₀' h).mp hh)

end UnitTrace
variable {R : ℝ} {Φ : E3 ≃ₜ X}

/-- Physical inner distance in units of the radius of the truncation. -/
structure LengthDomain (Φ : E3 ≃ₜ X) (S : Set X) (R : ℝ) where
  scale : 0 < R
  compact : IsCompact S
  connected : IsConnected S
  c : ℝ
  K : ℝ
  radius : 0 < c
  positive : 0 < K
  local_path : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ c * R → UnitTrace S x y (K * dist x y)

namespace LengthDomain

variable (U : LengthDomain Φ S R)

def lengths (S : Set X) (x y : X) := {a | UnitTrace S x y a}

def d (_U : LengthDomain Φ S R) (x y : X) := sInf (lengths S x y) / R

include U in
theorem reachable (hx : x ∈ S) (hy : y ∈ S) : (lengths S x y).Nonempty := by
  refine U.connected.isPreconnected.induction₂
    (fun u v => (lengths S u v).Nonempty) ?_ ?_ ?_ hx hy
  · intro u hu
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds u (mul_pos U.radius U.scale))] with v hv he
    exact ⟨_,U.local_path u hu v hv (by rw [dist_comm]; exact (mem_ball.mp he).le)⟩
  · rintro _ _ _ _ _ _ ⟨_,hu⟩ ⟨_,hv⟩
    exact ⟨_,UnitTrace.add hu hv⟩
  · rintro _ _ _ _ ⟨_,h⟩
    exact ⟨_,UnitTrace.rev h⟩

theorem below (S : Set X) (x y : X) : BddBelow (lengths S x y) :=
  ⟨dist x y,fun _ h => UnitTrace.lower h⟩

theorem lower (hx : x ∈ S) (hy : y ∈ S) : dist x y / R ≤ U.d x y :=
  div_le_div_of_nonneg_right
    (le_csInf (U.reachable hx hy) (fun _ h => UnitTrace.lower h)) U.scale.le

theorem upper (ha : UnitTrace S x y a) : U.d x y ≤ a / R :=
  div_le_div_of_nonneg_right (csInf_le (below S x y) ha) U.scale.le

theorem near (hx : x ∈ S) (hy : y ∈ S) (hd : dist x y ≤ U.c * R) :
    U.d x y ≤ U.K * dist x y / R := U.upper (U.local_path _ hx _ hy hd)

theorem self (hx : x ∈ S) : U.d x x = 0 :=
  le_antisymm (by simpa using U.upper (UnitTrace.refl hx)) (by simpa using U.lower hx hx)

theorem comm (x y : X) : U.d x y = U.d y x := by
  unfold d
  rw [show lengths S x y = lengths S y x from Set.ext fun _ => ⟨UnitTrace.rev,UnitTrace.rev⟩]

theorem triangle (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    U.d x z ≤ U.d x y + U.d y z := by
  unfold d
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ U.scale.le
  apply sub_le_iff_le_add.mp
  refine le_csInf (U.reachable hx hy) ?_
  intro u hu
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  refine le_csInf (U.reachable hy hz) ?_
  intro v hv
  rw [sub_le_iff_le_add,add_comm]
  exact csInf_le (below S x z) (UnitTrace.add hu hv)

structure Point (_U : LengthDomain Φ S R) where
  x : E3
  mem : Φ x ∈ S

def e (p : U.Point) := Φ p.x

theorem inj : Function.Injective U.e := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  obtain rfl : x = y := Φ.injective h
  rfl

def point (x : X) (hx : x ∈ S) : U.Point := ⟨Φ.symm x,by simpa⟩

theorem e_point (x : X) (hx : x ∈ S) : U.e (U.point x hx) = x := Φ.apply_symm_apply _

theorem image : range U.e = S :=
  subset_antisymm (by rintro _ ⟨p,rfl⟩; exact p.mem)
    (fun x hx => ⟨U.point _ hx,U.e_point x hx⟩)

instance metric : MetricSpace U.Point where
  dist p q := U.d (U.e p) (U.e q)
  dist_self p := U.self p.mem
  dist_comm p q := U.comm (U.e p) (U.e q)
  dist_triangle p q r := U.triangle p.mem q.mem r.mem
  eq_of_dist_eq_zero := by
    intro p q h
    have he := U.lower p.mem q.mem
    rw [show U.d (Φ p.x) (Φ q.x) = 0 from h,div_le_iff₀ U.scale,zero_mul] at he
    exact U.inj (dist_le_zero.mp he)

theorem distance (p q : U.Point) : dist p q = U.d (U.e p) (U.e q) := rfl

theorem ambient (p q : U.Point) : dist (U.e p) (U.e q) ≤ R * dist p q := by
  rw [mul_comm]
  exact (div_le_iff₀ U.scale).mp (U.lower p.mem q.mem)

theorem continuous : Continuous U.e := by
  have he : LipschitzWith R.toNNReal U.e := by
    apply LipschitzWith.of_dist_le_mul
    simpa [Real.coe_toNNReal _ U.scale.le] using U.ambient
  exact he.continuous

def home : U.Point ≃ₜ S where
  toFun p := ⟨U.e p,p.mem⟩
  invFun x := U.point x.val x.property
  left_inv p := U.inj (U.e_point _ _)
  right_inv x := Subtype.ext (U.e_point _ _)
  continuous_toFun := U.continuous.subtype_mk _
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hc := U.radius
    have hk := U.positive
    have hr := U.scale
    refine ⟨min (U.c*R) (ε * R / U.K),by positivity,fun y hy => ?_⟩
    rw [U.distance,U.e_point,U.e_point]
    have hh := lt_min_iff.mp hy
    exact (U.near y.property x.property hh.1.le).trans_lt
      ((div_lt_iff₀ hr).mpr ((lt_div_iff₀' hk).mp hh.2))

instance compactSpace : CompactSpace U.Point := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp U.compact
  exact U.home.symm.compactSpace

instance measurable : MeasurableSpace U.Point := borel _

instance borelSpace : BorelSpace U.Point := ⟨rfl⟩

theorem embedding : Topology.IsEmbedding U.e :=
  IsEmbedding.subtypeVal.comp U.home.isEmbedding

theorem to_point_continuous {Z : Type*} [TopologicalSpace Z] {A : Set Z} {f : Z → U.Point}
    (h : ContinuousOn (U.e ∘ f) A) : ContinuousOn f A :=
  U.embedding.continuousOn_iff.mpr h

theorem intrinsic : Intrinsic U.Point := by
  intro p q ε hε
  have h₀ : sInf (lengths S (U.e p) (U.e q)) < (dist p q + ε) * R :=
    (div_lt_iff₀ U.scale).mp (lt_add_of_pos_right (dist p q) hε)
  obtain ⟨l,hl,he⟩ := exists_lt_of_csInf_lt (U.reachable p.mem q.mem) h₀
  obtain ⟨ha,γ,hs,hp,hq,hγ⟩ := (show UnitTrace S (U.e p) (U.e q) l from hl)
  let f (t : ℝ) := U.point (γ (l*t)) (hs _)
  have hf (s t : ℝ) : dist (f s) (f t) ≤ l * |s-t| / R := by
    rw [U.distance,show U.e (f s) = γ (l*s) from U.e_point _ _,
      show U.e (f t) = γ (l*t) from U.e_point _ _,show l * |s-t| = |l*s-l*t| by rw [← mul_sub,abs_mul,abs_of_nonneg ha]]
    exact U.upper (UnitTrace.subpath hs hγ _ _)
  have hc : LipschitzWith (l/R).toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.coe_toNNReal _ (div_nonneg ha U.scale.le),Real.dist_eq,div_mul_eq_mul_div]
    exact hf s t
  refine ⟨f,hc.continuous.continuousOn,U.inj ?_,U.inj ?_,?_⟩
  · simp [f,U.e_point,hp]
  · simp [f,U.e_point,hq]
  refine (variation_bound (u := fun t => l*t/R) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro s _ t _ hst
    rw [← sub_div,← mul_sub,← abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hf t s
  simp only [mul_zero,zero_div,sub_zero,mul_one]
  exact ((div_lt_iff₀ U.scale).mpr he).le

end LengthDomain

end Cut

end StationaryEnds.RiemannianAppendix
