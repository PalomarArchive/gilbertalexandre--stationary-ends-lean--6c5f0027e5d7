module

public import StationaryEnds.RiemannianAppendix.SpinChord
public import StationaryEnds.RiemannianAppendix.SpinLinkProfile

/-!
# Parity for a symmetric secant profile

Resolve the diagonal with a positive displacement in a transverse
direction. A periodic cutoff leaves all longer chords unmodified.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

def Window (a : ℝ) (δ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 δ ∧ Function.Periodic δ 1 ∧
    (∀ x, δ x ∈ Icc (0:ℝ) 1) ∧ (∀ᶠ t in 𝓝 (0:ℝ), δ t = 1) ∧
    ∀ s ∈ Icc a (1/2), ∀ᶠ t in 𝓝 s, δ t = 0 ∧ δ (-t) = 0

theorem window_exists {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) : ∃ δ, Window a δ := by
  let f := fun t : ℝ => 1 - cos (t * (2 * π))
  have hc : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have h₀ : f 0 = 0 := by simp [f]
  have hmul : 0 < 2 * π := by positivity
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/2)) : s * (2*π) ∈ Icc 0 π :=
    ⟨mul_nonneg hs.1 hmul.le,(mul_le_mul_of_nonneg_right hs.2 hmul.le).trans_eq (by ring)⟩
  have hh := he a ⟨ha.le,by linarith⟩
  have hf : 0 < f a := by
    apply sub_pos.mpr
    rw [← cos_zero]
    exact Real.strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) hh (by positivity)
  let B : ContDiffBump (0:ℝ) := ⟨f a/4,f a/2,by positivity,by linarith⟩
  refine ⟨B ∘ f,(B.contDiff (n := 2)).comp (hc.of_le (by simp)),?_,
    fun _ => ⟨B.nonneg,B.le_one⟩,?_,?_⟩
  · intro s
    simp [f,add_mul,Real.cos_add_two_pi]
  · have ht : Tendsto f (𝓝 0) (𝓝 0) := by
      simpa [h₀] using hc.continuous.tendsto 0
    exact ht.eventually B.eventuallyEq_one
  intro s hs
  have hh' := Real.strictAntiOn_cos.antitoneOn hh (he s ⟨ha.le.trans hs.1,hs.2⟩)
    (mul_le_mul_of_nonneg_right hs.1 hmul.le)
  have hB : B.rOut < f s := lt_of_lt_of_le (show f a/2 < f a by linarith)
    (sub_le_sub_left hh' 1)
  filter_upwards [hc.continuous.continuousAt (lt_mem_nhds hB)] with t ht
  have hn : f (-t) = f t := by simp [f]

  have hz : B (f t) = 0 := B.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero]
    exact ht.le.trans (le_abs_self _))
  simp only [Function.comp_apply,hn,hz,and_self]

variable {γ ν : ℝ → E3} {a d : ℝ} {δ : ℝ → ℝ}

def Separated (γ ν : ℝ → E3) (d : ℝ) :=
  ∀ s t, ∀ r ∈ Ioc (0:ℝ) d, γ t - γ s + r • ν s ≠ 0

def Simple (γ : ℝ → E3) :=
  ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k

lemma window_direction_ne (hs : Simple γ) (hd : 0 < d) (h : Separated γ ν d)
    (hw : Window a δ) (z : Plane) :
    γ (z.1+z.2/2) - γ (z.1-z.2/2) + (d*δ z.2) • ν (z.1-z.2/2) ≠ 0 := by
  rcases (hw.2.2.1 z.2).1.eq_or_lt with he|he
  · rw [← he,mul_zero,zero_smul,add_zero,Ne,sub_eq_zero]
    intro hh
    obtain ⟨l,hl⟩ := hs _ _ hh
    have h₀ := hw.2.1.int_mul l 0
    rw [zero_add,mul_one,← show z.2 = (l:ℝ) by linarith,
      hw.2.2.2.1.self_of_nhds,← he] at h₀
    exact zero_ne_one h₀
  exact h _ _ _ ⟨mul_pos hd he,mul_le_of_le_one_right hd.le (hw.2.2.1 _).2⟩

lemma chord_smooth (hγ : ContDiff ℝ 2 γ) (hν : ContDiff ℝ 2 ν)
    (hs : Simple γ) (hd : 0 < d) (h : Separated γ ν d) (hw : Window a δ) :
    ContDiff ℝ 2 (chordDirection γ ν (fun t => d * δ t)) := by
  let F := fun z : Plane =>
    γ (z.1+z.2/2) - γ (z.1-z.2/2) + (d*δ z.2) • ν (z.1-z.2/2)
  have hδ := hw.1
  have hf : ContDiff ℝ 2 F := by unfold F; fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact ((smooth_normal (window_direction_ne hs hd h hw z)).of_le
    (by simp : (2:ℕ∞ω) ≤ ∞)).comp z (f := F) hf.contDiffAt

lemma chord_periodic (hγ : Function.Periodic γ 1) (hν : Function.Periodic ν 1)
    (D : ℝ → ℝ) : Function.Periodic (chordDirection γ ν D) (1,0) := by
  intro z
  simp only [chordDirection,Prod.fst_add,Prod.snd_add,add_zero]
  rw [show z.1+1+z.2/2 = z.1+z.2/2+1 by ring,
    show z.1+1-z.2/2 = z.1-z.2/2+1 by ring,hγ,hγ,hν]

lemma normal_neg (u : E3) : normal (-u) = -normal u := by simp [normal]

lemma chord_reflected (hw : Window a δ) :
    Reflected (chordDirection γ ν (fun t => d * δ t)) a (1/2) := by
  intro z hz
  filter_upwards [continuous_snd.continuousAt.eventually (hw.2.2.2.2 z.2 hz)] with w hh
  obtain ⟨s,t⟩ := w
  change δ t = 0 ∧ δ (-t) = 0 at hh
  simp only [mirror_eq,chordDirection,hh.1,hh.2,mul_zero,zero_smul,add_zero,neg_div,
    ← sub_eq_add_neg,sub_neg_eq_add,← normal_neg,neg_sub]

lemma chord_final (hw : Window a δ) (ha : a ≤ 1/2) (hγ : Function.Periodic γ 1)
    (s : ℝ) :
    chordDirection γ ν (fun t => d * δ t) (s+1/2,1/2) =
      -chordDirection γ ν (fun t => d * δ t) (s,1/2) := by
  have hz := (hw.2.2.2.2 _ (right_mem_Icc.mpr ha)).self_of_nhds.1
  simp only [chordDirection,hz,mul_zero,zero_smul,add_zero,
    show s+1/2+1/2/2 = s-1/2/2+1 by ring,show s+1/2-1/2/2 = s+1/2/2 by ring,
    hγ _,← normal_neg,neg_sub]

theorem secant_parity {M : ℝ → E3} {k : ℤ} (hγ : ContDiff ℝ 2 γ)
    (hν : ContDiff ℝ 2 ν) (hM : ContDiff ℝ 2 M)
    (hp : Function.Periodic γ 1) (hq : Function.Periodic ν 1) (hr : Function.Periodic M 1)
    (ht : independent γ ν M) (hm : Monodromy ν M k)
    (hs : Simple γ) (hd : 0 < d) (h : Separated γ ν d) :
    ∃ a : ℝ, 0 < a ∧ ∃ δ : ℝ → ℝ, Window a δ ∧ ∃ l : ℤ,
      swept (chordDirection γ ν (fun t => d * δ t)) (-(1/2)) (1/2) = -4*π*l ∧
      (-1:ℝ)^l = -(-1:ℝ)^k := by
  have ho (s) : Pair (ν s) (M s) := by
    obtain ⟨_,_,hl,_⟩ := hm
    exact (hl s).pair
  obtain ⟨a,ha,ha',hA⟩ := chord_band (hγ.of_le (by simp)) hν.continuous hM.continuous
    hp hq hr ht ho
  obtain ⟨δ,hw⟩ := window_exists ha ha'
  let D := fun t => d * δ t
  let n := chordDirection γ ν D
  have hD : 0 < D 0 := by simpa [D,hw.2.2.2.1.self_of_nhds] using hd
  have hu (z) : ‖n z‖ = 1 := normal_unit (window_direction_ne hs hd h hw z)

  have hl : row n 0 = ν := funext (chord_center D hD (fun s => (ho s).norm₁))
  have hm₀ : Monodromy (row n 0) (fun s => adapt (n (s,0)) (M s)) k := by
    rw [hl,show (fun s => adapt (n (s,0)) (M s)) = M from funext fun s => by
      rw [show n (s,0) = ν s from congrFun hl s,(ho s).adapt_self]]
    exact hm
  have hb : a ≤ 1/2 := by linarith
  exact ⟨a,ha,δ,hw,reflected_parity hu (chord_smooth hγ hν hs hd h hw)
    (chord_periodic hp hq D) ha.le hb hM hr (chord_reflected hw)
    (hA D hD) hm₀ (chord_final hw hb hp)⟩

theorem spin_of_even_link {M : ℝ → E3} {k : ℤ} (hγ : ContDiff ℝ 2 γ)
    (hν : ContDiff ℝ 2 ν) (hM : ContDiff ℝ 2 M)
    (hp : Function.Periodic γ 1) (hq : Function.Periodic ν 1) (hr : Function.Periodic M 1)
    (ht : independent γ ν M) (hm : Monodromy ν M k)
    (hs : Simple γ) (hd : 0 < d) (h : Separated γ ν d)
    (hl : ∃ l : ℤ, Even l ∧ Link (fun s => γ s - d • ν s) γ = 4*π*l) :
    (-1:ℝ)^k = -1 := by
  obtain ⟨a,_,δ,hw,l,he,hk⟩ := secant_parity hγ hν hM hp hq hr ht hm hs hd h
  obtain ⟨u,⟨t,ht⟩,hu⟩ := hl
  rw [link_profile hγ hν hp hq hd hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1.self_of_nhds hs h,
    neg_div] at hu
  change swept (chordDirection γ ν (fun t => d * δ t)) (-(1/2)) (1/2) = _ at hu
  have heq : (l:ℝ) = -u := mul_left_cancel₀ (show (4:ℝ)*π ≠ 0 by positivity) (by linarith)
  have hl : l = -u := by exact_mod_cast heq
  rw [hl,ht,zpow_neg,zpow_add₀ (by norm_num),sign_square,inv_one] at hk
  linarith

end Spin

end StationaryEnds.RiemannianAppendix.Cut
