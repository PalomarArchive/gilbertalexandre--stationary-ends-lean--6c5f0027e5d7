module

public import StationaryEnds.RiemannianAppendix.BlowdownTangentCells

/-!
# Compactness of matched cells

Each limiting pair remains on a radial geodesic. Compactness
transfers any strict separation of the tangent cells to the
physical chart without differentiating a physical cut map.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

def Calibrated (i : Fin D.m) (a b : ℝ) (x y : E3) : Prop :=
  D.radius i y / b = D.radius i x / a ∧
  D.sep i x y = |D.radius i y - D.radius i x|

variable {x y : E3} {a b r₀ : ℝ}

lemma Calibrated.symm {D : Disks P g} {i : Fin D.m}
    (h : D.Calibrated i a b x y) : D.Calibrated i b a y x :=
  ⟨h.1.symm,by rw [abs_sub_comm,← h.2]; exact dist_comm _ _⟩

lemma calibrated_of_limit (hS : Tendsto S atTop atTop) (i : Fin D.m)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hx : x ∈ closedBall 0 8) (hy : y ∈ closedBall 0 8)
    {u w : ℕ → E3} (hu : Tendsto u atTop (𝓝[closedBall 0 8] x))
    (hw : Tendsto w atTop (𝓝[closedBall 0 8] y))
    (hm : ∀ n, Match o r₀ a b (Φ (D.F (σ n) i (u n))) (Φ (D.F (σ n) i (w n)))) :
    D.Calibrated i a b x y := by
  have hh {z : E3} {f : ℕ → E3} (hz : z ∈ closedBall 0 8)
      (hf : Tendsto f atTop (𝓝[closedBall 0 8] z)) :
      Tendsto (fun n => height o r₀ (S (σ n)) (Φ (D.F (σ n) i (f n)))) atTop
        (𝓝 (D.radius i z)) := by
    simpa only [height,Function.comp_def,sub_div,sub_zero] using
      (D.radius_limit hS i hσ hz hf).sub ((tendsto_const_nhds (x:=r₀)).div_atTop (hS.comp hσ))
  have h₁ := hh hx hu
  have h₂ := hh hy hw
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (h₂.div_const b) (h₁.div_const a)
    (Eventually.of_forall fun n => (hm n).ratio_scaled _),
    tendsto_nhds_unique_of_eventuallyEq (D.distance_limit hS i hσ hx hy hu hw) (h₂.sub h₁).abs
      (((hS.comp hσ).eventually (eventually_gt_atTop 0)).mono fun n hn =>
        (hm n).length_scaled hn)⟩

variable {U K : Set E3}

lemma matched_interior (hS : Tendsto S atTop atTop) (i : Fin D.m) (r₀ : ℝ)
    (hu : IsCompact U) (hu' : U ⊆ closedBall 0 8)
    (hk : IsCompact K) (hk' : K ⊆ closedBall 0 8)
    {V : Set E3} (hv : IsOpen V)
    (h : ∀ x ∈ U, ∀ y ∈ K, D.Calibrated i a b x y → y ∈ V) :
    ∀ᶠ n in atTop, ∀ x ∈ U, ∀ y ∈ K,
      Match o r₀ a b (Φ (D.F n i x)) (Φ (D.F n i y)) → y ∈ V := by
  by_contra he
  obtain ⟨σ,hσ,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp he)
  push Not at hbad
  choose u hm w hn hf hg using hbad
  let f := fun n => (u n,w n)
  have hs : ∀ n, f n ∈ U ×ˢ K := fun n => ⟨hm n,hn n⟩
  obtain ⟨q,hq,τ,hτ,hc⟩ := (hu.prod hk).tendsto_subseq hs
  have hl := D.calibrated_of_limit (a:=a) (b:=b) (r₀:=r₀) hS i (hσ.comp hτ.tendsto_atTop)
    (hu' hq.1) (hk' hq.2) (u:=u ∘ τ) (w:=w ∘ τ)
    (tendsto_nhdsWithin_iff.mpr ⟨hc.fst_nhds,Eventually.of_forall fun n => hu' (hm (τ n))⟩)
    (tendsto_nhdsWithin_iff.mpr ⟨hc.snd_nhds,Eventually.of_forall fun n => hk' (hn (τ n))⟩)
    (fun n => hf (τ n))
  obtain ⟨n,hn⟩ := (hc.snd_nhds.eventually (hv.mem_nhds (h _ hq.1 _ hq.2 hl))).exists
  exact hg (τ n) hn

lemma matched_lift (hS : Tendsto S atTop atTop) (i : Fin D.m) (r₀ : ℝ)
    (hx : x ∈ closedBall 0 8) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ᶠ n in atTop, ball (Φ (D.F n i x)) (ρ * S n) ⊆ (Φ ∘ D.F n i) '' K)
    (hb : 0 < b) (hr : |b/a - 1| < ρ/64) :
    ∀ᶠ n in atTop, ∀ u ∈ closedBall 0 8, D.sep i u x < ρ/4 →
      ∀ z, Match o r₀ a b (Φ (D.F n i u)) z → z ∈ (Φ ∘ D.F n i) '' K := by
  filter_upwards [hc,hS.eventually (eventually_gt_atTop 0),
    D.in_window hS i r₀ (le_refl 32),
    Metric.tendstoUniformlyOn_iff.mp (D.uniform_distance hS i) _ (by positivity : 0 < ρ/4)]
    with n hn hs hw hd u hu he z hz
  apply hn
  have hd' := hd (u,x) ⟨hu,hx⟩
  dsimp only at hd'
  rw [Real.dist_eq,abs_lt] at hd'
  have ha : height o r₀ (S n) (Φ (D.F n i u)) ∈ Ioo 0 32 := by
    obtain ⟨h₁,h₂⟩ := hw u hu
    rw [mem_ball] at h₁
    rw [mem_closedBall] at h₂
    rw [height,mem_Ioo,lt_div_iff₀ hs,div_lt_iff₀ hs]
    constructor <;> linarith
  have hm := hz.separation hs hb
  have hh : ∀ h : ℝ, |h/a*b-h| = |h| * |b/a-1| := by
    intro h
    rw [← abs_mul,show h/a*b-h = h*(b/a-1) by ring]
  rw [hh,abs_of_pos ha.1] at hm
  rw [mem_ball,← div_lt_iff₀ hs]
  have ht := div_le_div_of_nonneg_right
    (dist_triangle z (Φ (D.F n i u)) (Φ (D.F n i x))) hs.le
  rw [add_div,dist_comm z (Φ (D.F n i u)),hm] at ht
  linarith [hd'.1,mul_lt_mul_of_pos_left hr ha.1,
    mul_lt_mul_of_pos_right ha.2 (by positivity : 0 < ρ / 64)]

def stretch (B : ℝ) (q : ℝ × ℕ) := (B * q.1,q.2)

lemma capture (hS : Tendsto S atTop atTop) (i : Fin D.m) (r₀ : ℝ)
    {c : E3} (hc : c ∈ closedBall 0 8)
    {ρ : ℝ} (hρ : 0 < ρ) (hk : IsCompact K) (hk' : K ⊆ closedBall 0 8)
    (hv : ∀ᶠ n in atTop, ball (Φ (D.F n i c)) (ρ * S n) ⊆ (Φ ∘ D.F n i) '' K)
    (hb : 0 < b) (hr : |b/a - 1| < ρ/64)
    (hx : x ∈ ball 0 8) (h₀ : D.sep i x c < ρ/4)
    {A M : E3 ≃L[ℝ] E3} {k B : ℝ} (hk₀ : 0 < k) (hk₁ : k < B)
    (h : ∀ᶠ u in 𝓝 x, ∀ w ∈ K, D.Calibrated i a b u w →
      probe y M w ≤ k * probe x A u) :
    ∀ᶠ q in mesh, ∀ u ∈ D.region i x A q, ∀ z, Match o r₀ a b u z →
      z ∈ D.region i y M (stretch B q) := by
  have ht : ContinuousAt (fun u => D.sep i u c) x :=
    (D.continuous_at i hx).tendsto.dist tendsto_const_nhds
  have hs : ∀ᶠ u in 𝓝 x, u ∈ ball 0 8 ∧ D.sep i u c < ρ/4 ∧
      ∀ w ∈ K, D.Calibrated i a b u w → probe y M w ≤ k * probe x A u :=
    (eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).and
      ((ht.eventually (gt_mem_nhds h₀)).and h)
  apply eventually_curry_iff.mpr
  filter_upwards [small_cell A hs,eventually_mem_nhdsWithin] with d hd hd'
  have hpos : 0 < d := hd'
  let V := {w | probe y M w < B*d}
  have h₁ : cell x A d ⊆ closedBall 0 8 := fun _ hu => ball_subset_closedBall (hd hu).1
  have h₂ : IsOpen V := isOpen_lt (continuous_probe _ _) continuous_const
  have h₃ : ∀ u ∈ cell x A d, ∀ w ∈ K, D.Calibrated i a b u w → w ∈ V := by
    intro u hu w hw he
    exact lt_of_le_of_lt (((hd hu).2.2 w hw he).trans
      (mul_le_mul_of_nonneg_left (mem_cell.mp hu) hk₀.le)) (mul_lt_mul_of_pos_right hk₁ hpos)
  filter_upwards [D.matched_lift hS i r₀ hc hρ hv hb hr,
    D.matched_interior hS i r₀ (compact_cell _ _ _) h₁ hk hk' h₂ h₃] with n hn hm
  rintro _ ⟨u,hu,rfl⟩ z hz
  obtain ⟨w,hw,rfl⟩ := hn u (h₁ hu) (hd hu).2.1 z hz
  have he : probe y M w < B*d := hm u hu w hw hz
  exact ⟨w,mem_cell.mpr he.le,rfl⟩

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
