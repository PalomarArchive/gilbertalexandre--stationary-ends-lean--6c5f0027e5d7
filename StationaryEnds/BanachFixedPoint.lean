module

public import StationaryEnds.InnerContraction

/-!
# Analytic maps with quantitative vanishing order

A single constant controls the size on a small ball and the Lipschitz
constant times its radius. This avoids losing a power in differences
of products, even for maps not vanishing at the center.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Common

open Set Filter Topology
open scoped ContDiff


variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n m : ℕ} {f f' : E → F} {g : E → G}

structure Bound (n : ℕ) (f : E → F) : Prop where
  analytic : AnalyticAt ℝ f 0
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
    (∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ C * r^n) ∧
    ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → r * ‖f x - f y‖ ≤ C * r^n * ‖x-y‖

namespace Bound

lemma add (hf : Bound n f) (hg : Bound n f') : Bound n (fun x => f x + f' x) := by
  obtain ⟨C,hC,h₁⟩ := hf.bound
  obtain ⟨D,hD,h₂⟩ := hg.bound
  refine ⟨hf.analytic.add hg.analytic,C+D,by positivity,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with r hr hs hr'
  have h : 0 < r := hr'
  constructor
  · intro x hx
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hr.1 x hx) (hs.1 x hx))
  intro x y hx hy
  rw [add_sub_add_comm,add_mul,add_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) h.le) ?_
  rw [mul_add]
  exact add_le_add (hr.2 x y hx hy) (hs.2 x y hx hy)

lemma clm (hf : Bound n f) (L : F →L[ℝ] G) : Bound n (fun x => L (f x)) := by
  obtain ⟨C,hC,h₁⟩ := hf.bound
  refine ⟨L.analyticAt _ |>.comp hf.analytic,‖L‖ * C,by positivity,?_⟩
  filter_upwards [h₁,self_mem_nhdsWithin] with r hr hr'
  have h : 0 < r := hr'
  constructor
  · intro x hx
    rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hr.1 x hx) (norm_nonneg _))
  intro x y hx hy
  rw [← map_sub,mul_assoc ‖L‖ C,mul_assoc ‖L‖]
  refine le_trans (mul_le_mul_of_nonneg_left (L.le_opNorm _) h.le) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hr.2 x y hx hy) (norm_nonneg _)

lemma neg (hf : Bound n f) : Bound n (fun x => -f x) :=
  hf.clm (-(ContinuousLinearMap.id ℝ F))

lemma sub (hf : Bound n f) (hg : Bound n f') : Bound n (fun x => f x - f' x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma pair (hf : Bound n f) (hg : Bound n g) : Bound n (fun x => (f x,g x)) := by
  have h := (hf.clm (ContinuousLinearMap.inl ℝ F G)).add
    (hg.clm (ContinuousLinearMap.inr ℝ F G))
  simpa using h

lemma fst {k : E → F × G} (h : Bound n k) : Bound n (fun x => (k x).1) :=
  h.clm (ContinuousLinearMap.fst ℝ F G)

lemma snd {k : E → F × G} (h : Bound n k) : Bound n (fun x => (k x).2) :=
  h.clm (ContinuousLinearMap.snd ℝ F G)

lemma shrink (h : Bound n f) (hm : m ≤ n) : Bound m f := by
  obtain ⟨C,hC,h₁⟩ := h.bound
  refine ⟨h.analytic,C,hC,?_⟩
  filter_upwards [h₁,self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with r hr hr' hr''
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (show 0 < r from hr').le hr''.le hm) hC
  exact ⟨fun x hx => (hr.1 x hx).trans he,
    fun x y hx hy => (hr.2 x y hx hy).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

lemma smul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R G] [IsBoundedSMul R G] [IsScalarTower ℝ R G]
    {u : E → R} (hu : Bound n u) (hg : Bound m g) :
    Bound (n+m) (fun x => u x • g x) := by
  obtain ⟨C,hC,h₁⟩ := hu.bound
  obtain ⟨D,hD,h₂⟩ := hg.bound
  refine ⟨hu.analytic.smul hg.analytic,2*C*D,by positivity,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with r hr hs hr'
  have h : 0 < r := hr'
  have he : 2*C*D*r^(n+m) = 2*(C*r^n)*(D*r^m) := by rw [pow_add]; ring
  rw [he]
  constructor
  · intro x hx
    refine (norm_smul_le _ _).trans ?_
    gcongr
    · exact (hr.1 x hx).trans (by nlinarith [mul_nonneg hC (pow_nonneg h.le n)])
    exact hs.1 x hx
  intro x y hx hy
  have hv : u x • g x - u y • g y = (u x-u y) • g x + u y • (g x-g y) := by
    rw [sub_smul,smul_sub]; abel
  rw [hv]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))) h.le).trans ?_
  rw [mul_add,← mul_assoc,mul_left_comm r ‖u y‖]
  refine (add_le_add (mul_le_mul (hr.2 x y hx hy) (hs.1 x hx)
    (norm_nonneg _) (by positivity)) (mul_le_mul (hr.1 y hy) (hs.2 x y hx hy)
      (by positivity) (by positivity))).trans ?_
  exact le_of_eq (by ring)

lemma mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {u v : E → R}
    (hu : Bound n u) (hv : Bound m v) : Bound (n+m) (fun x => u x * v x) :=
  hu.smul hv

lemma one (ha : AnalyticAt ℝ f 0) (h0 : f 0 = 0) : Bound 1 f := by
  obtain ⟨C,t,ht,hc⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  refine ⟨ha,C,C.coe_nonneg,?_⟩
  filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with δ hδ hδ'
  have hh : 0 < δ := hδ'
  have hs (x : E) (hx : ‖x‖ ≤ δ) : x ∈ t :=
    he (by simpa using hx.trans hδ.le)
  rw [pow_one]
  constructor
  · intro x hx
    have h := hc.norm_sub_le (hs x hx) (mem_of_mem_nhds ht)
    rw [h0,sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx C.coe_nonneg)
  intro x y hx hy
  rw [mul_comm (C:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc.norm_sub_le (hs x hx) (hs y hy)) hh.le

lemma const (a : F) : Bound 0 (fun _ : E => a) := by
  refine ⟨analyticAt_const,‖a‖,norm_nonneg _,Eventually.of_forall fun r => ?_⟩
  simp only [pow_zero,mul_one,le_refl,implies_true,sub_self,norm_zero,mul_zero,true_and]
  exact fun _ _ _ _ => by positivity

lemma zero : Bound n (fun _ : E => (0 : F)) := by
  refine ⟨analyticAt_const,0,le_rfl,Eventually.of_forall fun r => ?_⟩
  simp

lemma of_analytic (ha : AnalyticAt ℝ f 0) : Bound 0 f := by
  have h : Bound 1 (fun x => f x - f 0) :=
    one (ha.sub analyticAt_const) (sub_self _)
  simpa only [sub_add_cancel] using (h.shrink (Nat.zero_le 1)).add (const (f 0))

lemma sum {ι : Type*} (s : Finset ι) {p : ι → E → F}
    (h : ∀ i, Bound n (p i)) : Bound n (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (E := E) (F := F) (n := n))
  | @insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

lemma congr (hf : Bound n f) (he : f =ᶠ[𝓝 0] f') : Bound n f' := by
  obtain ⟨r,hr,hg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  obtain ⟨C,hC,h₁⟩ := hf.bound
  refine ⟨hf.analytic.congr he,C,hC,?_⟩
  filter_upwards [h₁,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with s hs hs'
  have he' (x : E) (hx : ‖x‖ ≤ s) : f x = f' x := hg (by simpa using hx.trans hs'.le)
  constructor
  · intro x hx
    rw [← he' x hx]
    exact hs.1 x hx
  intro x y hx hy
  rw [← he' x hx,← he' y hy]
  exact hs.2 x y hx hy

theorem at_zero (hf : Bound n f) (hn : 0 < n) : f 0 = 0 := by
  obtain ⟨C,hC,h₁⟩ := hf.bound
  have ht : Tendsto (fun r : ℝ => C * r^n) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (tendsto_const_nhds (x := C)).mul
      ((tendsto_id' (x := 𝓝[>] (0:ℝ)) (y := 𝓝 (0:ℝ))).mpr nhdsWithin_le_nhds |>.pow n)
  have he : ‖f 0‖ ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [h₁,self_mem_nhdsWithin] with r hr hr'
    exact hr.1 _ (by simpa using (show 0 < r from hr').le)
  exact norm_le_zero_iff.mp he

theorem quadratic (hf : Bound 2 f) : HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  obtain ⟨C,hC,h₁⟩ := hf.bound
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  have h₂ : Tendsto (fun x : E => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using continuous_norm.continuousAt (x := (0:E)) |>.tendsto
  have h₃ : Tendsto (fun x : E => C * ‖x‖) (𝓝 0) (𝓝 0) := by simpa using h₂.const_mul C
  filter_upwards [h₂.eventually (eventually_nhdsWithin_iff.mp h₁),h₃.eventually
    (eventually_lt_nhds hc)] with x hx hx'
  simp only [zero_add,hf.at_zero (by decide),sub_zero,zero_apply]
  by_cases he : x = 0
  · rw [he,hf.at_zero (by decide)]
    simp
  refine ((hx (norm_pos_iff.mpr he)).1 x le_rfl).trans ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx'.le (norm_nonneg _)

theorem comp {u : F → G} (hu : Bound n u) (hf : Bound 1 f) :
    Bound n (fun x => u (f x)) := by
  obtain ⟨C,hC,h₁⟩ := hf.bound
  obtain ⟨D,hD,h₂⟩ := hu.bound
  let K := C+1
  have hk : 0 < K := by positivity
  have ht : Tendsto (fun r : ℝ => K*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_right (nhdsWithin_le_nhds :
        𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul K
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hk hr
  have ha : AnalyticAt ℝ u (f 0) := by rw [hf.at_zero one_pos]; exact hu.analytic
  refine ⟨ha.comp hf.analytic,D*K^n,by positivity,?_⟩
  filter_upwards [h₁,ht.eventually h₂,self_mem_nhdsWithin] with r hr hs hr'
  have h : 0 < r := hr'
  have he : C * r^1 ≤ K*r := by rw [pow_one]; gcongr; exact le_add_of_nonneg_right zero_le_one
  have hg (x : E) (hx : ‖x‖ ≤ r) := (hr.1 x hx).trans he
  rw [mul_assoc D,← mul_pow]
  refine ⟨fun x hx => hs.1 _ (hg _ hx),?_⟩
  intro x y hx hy
  have hq := hs.2 _ _ (hg _ hx) (hg _ hy)
  apply le_of_mul_le_mul_left _ (mul_pos hk h)
  calc (K*r) * (r*‖u (f x) - u (f y)‖) = r*((K*r)*‖u (f x)-u (f y)‖) := by ring
    _ ≤ r*(D*(K*r)^n*‖f x-f y‖) := mul_le_mul_of_nonneg_left hq h.le
    _ = D*(K*r)^n*(r*‖f x-f y‖) := by ring
    _ ≤ D*(K*r)^n*(K*r*‖x-y‖) :=
      mul_le_mul_of_nonneg_left ((hr.2 x y hx hy).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (by positivity)
    _ = _ := by ring

/-- The order and the Lipschitz order hold with one common constant
on every sufficiently small closed ball. -/
theorem estimates [CompleteSpace F] (hf : Bound (n+1) f) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      AnalyticOnNhd ℝ f (Metric.closedBall 0 δ) ∧
      (∀ x, ‖x‖ ≤ δ → ‖f x‖ ≤ C * δ^(n+1)) ∧
      ∀ x y, ‖x‖ ≤ δ → ‖y‖ ≤ δ → ‖f x - f y‖ ≤ C * δ^n * ‖x-y‖ := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (eventually_nhdsWithin_iff.mp hb)
  obtain ⟨s,hs,ha⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf.analytic.eventually_analyticAt
  refine ⟨C+1,min r s,by positivity,lt_min hr hs,?_⟩
  intro δ hδ h
  obtain ⟨h₁,h₂⟩ := he (show δ ∈ Metric.closedBall (0:ℝ) r by
    simpa [Real.norm_eq_abs,abs_of_pos hδ] using h.trans (min_le_left _ _)) hδ
  refine ⟨fun x hx => ha (Metric.closedBall_subset_closedBall
    (h.trans (min_le_right r s)) hx),?_,?_⟩
  · intro x hx
    exact (h₁ x hx).trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)
  intro x y hx hy
  apply le_of_mul_le_mul_left _ hδ
  refine (h₂ x y hx hy).trans ?_
  calc C * δ^(n+1) * ‖x-y‖ ≤ (C+1) * δ^(n+1) * ‖x-y‖ := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
    _ = _ := by rw [pow_succ]; ring

end Bound

section Fixed

variable [CompleteSpace E] [CompleteSpace F]

/-- Real analytic inversion at a fixed point with identity derivative,
including Banach spaces of arbitrary dimension. -/
theorem analytic_inverse {φ : E → E} (ha : AnalyticAt ℝ φ 0) (h₀ : φ 0 = 0)
    (hd : HasFDerivAt φ (ContinuousLinearMap.id ℝ E) 0) :
    ∃ ψ : E → E, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ ∀ᶠ x in 𝓝 0, φ (ψ x) = x := by
  let e := ContinuousLinearEquiv.refl ℝ E
  have h : HasStrictFDerivAt φ e.toContinuousLinearMap 0 := by
    change HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ E) 0
    rw [← hd.fderiv]
    exact ha.hasStrictFDerivAt
  let R := h.toOpenPartialHomeomorph φ
  have hs : (0:E) ∈ R.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  obtain ⟨p,hp⟩ := ha
  have he : p 1 = (continuousMultilinearCurryFin1 ℝ E E).symm e.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 ℝ E E).injective
    rw [← hp.fderiv_eq,hd.fderiv]
    exact ((continuousMultilinearCurryFin1 ℝ E E).apply_symm_apply _).symm
  have hi : AnalyticAt ℝ R.symm (φ 0) := (R.hasFPowerSeriesAt_symm hs hp he).analyticAt
  have hv : R.symm (φ 0) = 0 := R.left_inv hs
  have hr : ∀ᶠ x in 𝓝 (φ 0), φ (R.symm x) = x := h.eventually_right_inverse
  rw [h₀] at hi hv hr
  exact ⟨R.symm,hi,hv,hr⟩

theorem analytic_fixed {P : E × F → F} (hP : Bound 2 P) :
    ∃ a : E → F, Bound 2 a ∧ ∀ᶠ x in 𝓝 0, P (x,a x) = a x := by
  let Q := fun u : E × F => ((0:E),P u)
  have hQ : Bound 2 Q := Bound.zero.pair hP
  have ha : AnalyticAt ℝ (fun u => u - Q u) 0 := analyticAt_id.sub hQ.analytic
  have hd := (hasFDerivAt_id (𝕜 := ℝ) (0:E × F)).sub hQ.quadratic
  rw [sub_zero] at hd
  obtain ⟨ψ,hψ,h₀,hi⟩ := analytic_inverse ha
    (by rw [hQ.at_zero (by decide),sub_zero]) hd
  let a := fun x => (ψ (x,0)).2
  have hb : Bound 1 a := by
    have hc : Bound 1 ψ := Bound.one hψ h₀
    have hj : Bound 1 (fun x : E => (x,(0:F))) := (Bound.one analyticAt_id rfl).pair Bound.zero
    exact (hc.comp hj).snd
  have he : ∀ᶠ x in 𝓝 (0:E), P (x,a x) = a x := by
    have ht : Tendsto (fun x : E => (x,(0:F))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hi] with x hx
    have h₁ := congrArg Prod.fst hx
    have h₂ := congrArg Prod.snd hx
    simp only [Q,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_eq_zero] at h₁ h₂
    have he : ψ (x,0) = (x,a x) := Prod.ext h₁ rfl
    exact (congrArg P he).symm.trans h₂.symm
  exact ⟨a,(hP.comp ((Bound.one analyticAt_id rfl).pair hb)).congr he,he⟩

end Fixed

omit [NormedSpace ℝ F] in
theorem belongs_of_contraction {P : F → F} {z : F} {r : ℝ} {S : Set F}
    (hS : IsClosed S) (h₀ : 0 ∈ S) (hz : ‖z‖ ≤ r) (he : P z = z)
    (hp : ∀ y ∈ S, ‖y‖ ≤ r → P y ∈ S ∧ ‖P y‖ ≤ r ∧
      ‖P z - P y‖ ≤ (1/2:ℝ) * ‖z-y‖) : z ∈ S := by
  have h (n : ℕ) : ∃ y ∈ S, ‖y‖ ≤ r ∧ ‖z-y‖ ≤ (1/2:ℝ)^n * ‖z‖ := by
    induction n with
    | zero => exact ⟨0,h₀,by simpa using (norm_nonneg z).trans hz,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,hy',hn⟩ := ih
      obtain ⟨hu,hv,hw⟩ := hp y hy hy'
      rw [he] at hw
      refine ⟨_,hu,hv,hw.trans ?_⟩
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left hn (by norm_num)
  rw [← hS.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n * ‖z‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const ‖z‖
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_lt_nhds hε)).exists
  obtain ⟨y,hy,_,hh⟩ := h n
  exact ⟨y,hy,by rw [dist_eq_norm]; exact hh.trans_lt hn⟩

/-- A closed constraint preserved near the origin passes to the
analytic solution by the geometric convergence of Picard iterates. -/
theorem constrained_fixed [CompleteSpace E] [CompleteSpace F]
    {P : E × F → F} (hP : Bound 2 P) {S : Set F} (hS : IsClosed S)
    (h₀ : 0 ∈ S) (hi : ∀ᶠ q in 𝓝 (0:E × F), q.2 ∈ S → P q ∈ S) :
    ∃ a : E → F, Bound 2 a ∧ ∀ᶠ x in 𝓝 0, P (x,a x) = a x ∧ a x ∈ S := by
  obtain ⟨a,ha,he⟩ := analytic_fixed hP
  obtain ⟨C,ε,hC,hε,hb⟩ := hP.estimates
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  let r := min ε (min R ((1/2) / C))
  have hp : 0 < r := by unfold r; positivity
  have hs : r ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : C*r ≤ 1/2 := by
    rw [mul_comm,← le_div_iff₀ hC]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hbound := (hb r hp (min_le_left _ _)).2
  have ht : Tendsto (fun x => (x,a x)) (𝓝 0) (𝓝 0) := by
    have hu := ha.analytic.continuousAt.tendsto
    rw [ha.at_zero (by decide)] at hu
    exact tendsto_id.prodMk_nhds hu
  refine ⟨a,ha,?_⟩
  filter_upwards [he,ht.eventually (eventually_mem_set.mpr
    (Metric.closedBall_mem_nhds (0:E × F) hp))] with x hx hu
  have hxr : ‖(x,a x)‖ ≤ r := by simpa using hu
  obtain ⟨hx₁,hx₂⟩ := norm_prod_le_iff.mp hxr
  refine ⟨hx,belongs_of_contraction (P := fun y => P (x,y)) hS h₀ hx₂ hx ?_⟩
  intro y hy hy'
  have hxy : ‖(x,y)‖ ≤ r := norm_prod_le_iff.mpr ⟨hx₁,hy'⟩
  refine ⟨hr (show (x,y) ∈ Metric.closedBall (0:E × F) R by simpa using hxy.trans hs) hy,?_,?_⟩
  · refine (hbound.1 _ hxy).trans ?_
    rw [pow_two,← mul_assoc]
    exact mul_le_of_le_one_left hp.le (hsmall.trans (by norm_num))
  have hd := hbound.2 _ _ hxr hxy
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_right (norm_nonneg _),pow_one] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))

open Matrix
open scoped Matrix.Norms.Operator

abbrev I := Fin 3
abbrev Mat (A : Type*) := Matrix I I A

namespace Bound

def entryL (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (i j : I) :
    Mat F →L[ℝ] F :=
  ⟨entryLinearMap ℝ F i j,continuous_id.matrix_elem i j⟩

def singleL (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (i j : I) :
    F →L[ℝ] Mat F :=
  ⟨singleLinearMap ℝ i j,continuous_matrix fun k l => by
    change Continuous (fun a : F => Matrix.single i j a k l)
    simp only [Matrix.single_apply]
    exact continuous_id.if_const _ continuous_zero⟩

lemma entry {A : E → Mat F} (h : Bound n A) (i j : I) :
    Bound n (fun x => A x i j) := h.clm (entryL F i j)

lemma matrix {A : E → Mat F} (h : ∀ i j, Bound n (fun x => A x i j)) :
    Bound n A := by
  have he : A = fun x => ∑ i, ∑ j, singleL F i j (A x i j) := by
    ext x i j
    simp [Matrix.sum_apply,singleL,Matrix.single_apply,ite_and]
  rw [he]
  exact sum _ fun i => sum _ fun j => (h i j).clm (singleL F i j)

lemma trace {A : E → Mat F} (h : Bound n A) :
    Bound n (fun x => (A x).trace) :=
  sum _ fun i => h.entry i i

lemma scale (c : ℝ) (hf : Bound n f) : Bound n (fun x => c • f x) :=
  hf.clm (c • ContinuousLinearMap.id ℝ F)

lemma inv {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {u : E → A}
    (ha : AnalyticAt ℝ u 0) (h : u 0 = 1) :
    Bound 0 (fun x => Ring.inverse (u x)) := by
  have hv : AnalyticAt ℝ Ring.inverse (u 0) := by
    rw [h]
    exact analyticAt_inverse (1 : Aˣ)
  exact of_analytic (hv.comp ha)

theorem units {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {u : E → A} (ha : AnalyticAt ℝ u 0) (h : u 0 = 1) : ∀ᶠ x in 𝓝 0, IsUnit (u x) := by
  have hh : u 0 ∈ {x | IsUnit x} := by rw [h]; exact isUnit_one
  exact ha.continuousAt.eventually (Units.isOpen.eventually_mem hh)

theorem inv_sub {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {u : E → A} (hu : Bound n u) (h : u 0 = 0) :
    Bound n (fun x => 1 - Ring.inverse (1+u x)) := by
  have ha : AnalyticAt ℝ (fun x => 1 + u x) 0 := analyticAt_const.add hu.analytic
  have he : 1 + u 0 = 1 := by rw [h,add_zero]
  refine (hu.mul (inv ha he)).congr ?_
  filter_upwards [units ha he] with x hx
  have hm := Ring.mul_inverse_cancel (1 + u x) hx
  rw [add_mul,one_mul] at hm
  exact eq_sub_of_add_eq' hm

end Bound

end StationaryEnds.Common
