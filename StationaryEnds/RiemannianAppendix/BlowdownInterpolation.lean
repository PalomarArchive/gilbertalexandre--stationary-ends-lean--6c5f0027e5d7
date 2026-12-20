module

public import StationaryEnds.RiemannianAppendix.BlowdownFamilies

/-!
# Local interpolation for derivatives of arbitrary finite order

A first difference along each unit vector detects the first derivative
up to an error controlled by a uniform second derivative bound. Iterating
this argument promotes convergence of values to convergence of all jets
on compact subsets of the open limit region.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E3} {f : ℕ → E3 → F} {U : Set E3}

/-- Uniform smallness on a possibly shrinking neighborhood. -/
def SmallAt (f : ℕ → E3 → F) (x : E3) :=
  ∀ ε > (0:ℝ), ∀ᶠ p in around x, ‖f p.1 p.2‖ ≤ ε

lemma around_ball {P : ℕ → E3 → Prop}
    (h : ∀ᶠ p in around x, P p.1 p.2) :
    ∃ r > (0:ℝ), ∀ᶠ n in atTop, ∀ y ∈ closedBall x r, P n y := by
  obtain ⟨Z,hZ,V,hV,hq⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hV
  exact ⟨r,hr,hZ.mono fun _ hn _ hy => hq hn (hs hy)⟩

namespace BoundedJets

theorem small (hf : BoundedJets f x)
    (hc : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ‖f n x‖ ≤ ε) : SmallAt f x := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := hf.bound 1
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hh : ∀ᶠ p in around x, DifferentiableAt ℝ (f p.1) p.2 ∧
      ‖fderiv ℝ (f p.1) p.2‖ ≤ C := by
    filter_upwards [hf.smooth,hb] with p hp hq
    exact ⟨hp.differentiableAt (by simp),by
      rw [← norm_iteratedFDeriv_one]
      exact hq _ le_rfl⟩
  obtain ⟨r,hr,hk⟩ := around_ball (P := fun n y =>
    DifferentiableAt ℝ (f n) y ∧ ‖fderiv ℝ (f n) y‖ ≤ C) hh
  have hu := hc _ (half_pos hε)
  have hs := closedBall_mem_nhds x (lt_min hr (div_pos (half_pos hε) hC'))
  filter_upwards [tendsto_fst.eventually hk,tendsto_fst.eventually hu,
    tendsto_snd.eventually (eventually_mem_set.mpr hs)] with p hp hq ht
  rw [mem_closedBall,dist_eq_norm,le_min_iff] at ht
  have hy : p.2 ∈ closedBall x r := mem_closedBall.mpr (by rw [dist_eq_norm]; exact ht.1)
  have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hy => (hp _ hy).1) (fun _ hy => (hp _ hy).2) (mem_closedBall_self hr.le) hy
  have h' := (le_div_iff₀ hC').mp ht.2
  linarith [norm_le_norm_sub_add (f p.1 p.2) (f p.1 x)]

lemma difference {a : E3 → F} {d C ε : ℝ} (hd : 0 < d) (hC : 0 < C)
    (he : 0 < ε) (hs : C*d ≤ ε/2)
    (ha : ∀ u ∈ closedBall x d, DifferentiableAt ℝ a u ∧
      DifferentiableAt ℝ (fderiv ℝ a) u ∧ ‖fderiv ℝ (fderiv ℝ a) u‖ ≤ C)
    (hb : ∀ u ∈ closedBall x d, ‖a u‖ ≤ ε*d/4) :
    ‖fderiv ℝ a x‖ ≤ ε := by
  let L := fderiv ℝ a x
  have hx : x ∈ closedBall x d := mem_closedBall_self hd.le
  have h (u : E3) (hu : u ∈ closedBall x d) : ‖fderiv ℝ a u - L‖ ≤ ε/2 := by
    have h₁ := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (ha z hz).2.1) (fun z hz => (ha z hz).2.2) hx hu
    have h₂ := mem_closedBall.mp hu
    rw [dist_eq_norm] at h₂
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ hC.le).trans hs)
  let g := a - ⇑L
  have hg (u : E3) (hu : u ∈ closedBall x d) :
      HasFDerivAt g (fderiv ℝ a u - L) u :=
    (ha u hu).1.hasFDerivAt.sub L.hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_of_unit_norm he.le (fun v hv => ?_)
  let y := x + d • v
  have hy : ‖y - x‖ = d := by
    simp [y,norm_smul_of_nonneg hd.le,hv]
  have hy' : y ∈ closedBall x d := mem_closedBall.mpr (by rw [dist_eq_norm,hy])
  have hr := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hg u hu).differentiableAt) (fun u hu => by
      rw [(hg u hu).fderiv]
      exact h u hu) hx hy'
  rw [hy,show g y - g x = a y - a x - d • L v by
    change a y - L y - (a x - L x) = _
    rw [show y = x + d • v from rfl,map_add,map_smul]; abel] at hr
  rw [norm_sub_rev] at hr
  have h₃ := norm_le_norm_sub_add (d • L v) (a y - a x)
  rw [norm_smul_of_nonneg hd.le] at h₃
  apply le_of_mul_le_mul_left _ hd
  change d * ‖L v‖ ≤ _
  linarith [norm_sub_le (a y) (a x),hb y hy',hb x hx]

lemma deriv_small (hU : IsOpen U) (hb : ∀ y ∈ U, BoundedJets f y)
    (hf : ∀ y ∈ U, SmallAt f y) (hx : x ∈ U) :
    SmallAt (fun n => fderiv ℝ (f n)) x := by
  apply (hb x hx).deriv.small
  intro ε he
  obtain ⟨C,hC,hc⟩ := (hb x hx).deriv.deriv.bound 0
  have hC' := zero_lt_one.trans_le hC
  let P (n : ℕ) (u : E3) := DifferentiableAt ℝ (f n) u ∧
    DifferentiableAt ℝ (fderiv ℝ (f n)) u ∧ ‖fderiv ℝ (fderiv ℝ (f n)) u‖ ≤ C
  have hp : ∀ᶠ p in around x, P p.1 p.2 := by
    filter_upwards [(hb x hx).smooth,(hb x hx).deriv.smooth,hc] with p h₁ h₂ h₃
    exact ⟨h₁.differentiableAt (by simp),h₂.differentiableAt (by simp),
      by simpa only [norm_iteratedFDeriv_zero] using h₃ 0 le_rfl⟩
  obtain ⟨r,hr,hk⟩ := around_ball (P := P) hp
  obtain ⟨s,hs,hv⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let d := min r (min s (ε/2/C))
  have hd : 0 < d := lt_min hr (lt_min hs (div_pos (half_pos he) hC'))
  have h₁ : d ≤ r := min_le_left _ _
  have h₂ : d ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : d ≤ ε/2/C := (min_le_right _ _).trans (min_le_right _ _)
  have hl := on_compact (isCompact_closedBall x d) (P := fun n y => ‖f n y‖ ≤ ε*d/4)
    (fun y hy => hf y (hv (closedBall_subset_closedBall h₂ hy)) _ (by positivity))
  filter_upwards [hk,hl] with n hn hn'
  exact difference hd hC' he (by linarith [(le_div_iff₀ hC').mp h₃])
    (fun _ hu => hn _ (closedBall_subset_closedBall h₁ hu)) hn'

theorem small_orders (hU : IsOpen U) (j : ℕ)
    (hb : ∀ y ∈ U, BoundedJets f y) (hf : ∀ y ∈ U, SmallAt f y)
    (hx : x ∈ U) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in around x, ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ ε := by
  induction j generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hf x hx ε he
  | succ j ih =>
    have hh := ih (f := fun n => fderiv ℝ (f n))
      (fun y hy => (hb y hy).deriv) (fun _ hy => deriv_small hU hb hf hy)
    simpa only [norm_iteratedFDeriv_fderiv] using hh

/-- Local bounds of every finite order and pointwise convergence imply
convergence of all the jets on every compact interior set. -/
theorem compact (hU : IsOpen U) (hb : ∀ y ∈ U, BoundedJets f y)
    (hf : ∀ y ∈ U, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ‖f n y‖ ≤ ε)
    {K : Set E3} (hK : IsCompact K) (hs : K ⊆ U) (j : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (f n) y‖ ≤ ε :=
  on_compact hK (fun _ hy => small_orders hU j hb
    (fun z hz => (hb z hz).small (hf z hz)) (hs hy) he)

end BoundedJets

end StationaryEnds.RiemannianAppendix.Blowdown
