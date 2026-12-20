module

public import StationaryEnds.Completion.SurfaceMarkov

/-!
# The mean-zero inverse for a locally positive Markov kernel

A continuous bump propagates under the transpose to a strictly positive
function in finitely many steps. This gives a common lower bound for the
forward transitions. Integral preservation then gives summable iterates
on the zero-mean subspace and a continuous solution by summation.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Transition

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {σ : Measure X} [IsFiniteMeasure σ] [σ.IsOpenPosMeasure] (T : Transition σ)
  {r c : ℝ} {x y : X} {g : C(X,ℝ)}

theorem propagate (hc : 0 < c) (h : ∀ x y, dist x y < r → c ≤ T.k x y)
    (hg : 0 ≤ g) (hx : 0 < g x) (hy : dist x y < r) : 0 < T.adj g y := by
  rw [adj_apply,integral_pos_iff_support_of_nonneg
    (f := fun u => T.k u y * g u) (fun u => mul_nonneg (T.nonneg u y) (hg u)) (T.col y g)]
  apply Measure.measure_pos_of_mem_nhds σ (x := x)
  filter_upwards [g.continuous.continuousAt.eventually (lt_mem_nhds hx),
    (continuousAt_id.dist continuousAt_const).eventually (gt_mem_nhds hy)] with u hu hv
  exact (mul_pos (hc.trans_le (h u y hv)) hu).ne'

omit [BorelSpace X] [CompactSpace X] [IsFiniteMeasure σ] [σ.IsOpenPosMeasure] in
theorem iter_adj_nonneg (hg : 0 ≤ g) (n : ℕ) : 0 ≤ T.adj^[n] g := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact T.adj_nonneg ih

variable [ConnectedSpace X]

theorem spread (hg : 0 ≤ g) (hx : 0 < g x) :
    ∃ n : ℕ, ∃ a > (0:ℝ), ∀ y, a ≤ T.adj^[n] g y := by
  obtain ⟨r,hr,c,hc,h⟩ := T.minor
  let U := fun n => {y : X | 0 < T.adj^[n] g y}
  have ho (n) : IsOpen (U n) := isOpen_lt continuous_const (T.adj^[n] g).continuous
  have hi (n) (z : X) (hz : z ∈ U n) (w : X) (hw : dist z w < r) : w ∈ U (n+1) := by
    change 0 < T.adj^[n+1] g w
    rw [Function.iterate_succ_apply']
    exact T.propagate hc h (T.iter_adj_nonneg hg n) hz hw
  have hm : Monotone U := monotone_nat_of_le_succ fun n y hy =>
    hi n y hy y (by simpa using hr)
  have hc' : IsClosed (⋃ n, U n) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro z hz
    refine mem_of_superset (ball_mem_nhds _ hr) ?_
    intro w hw h'
    obtain ⟨n,hn⟩ := mem_iUnion.mp h'
    exact hz (mem_iUnion.mpr ⟨n+1,hi n w hn z hw⟩)
  have hu : (⋃ n, U n) = univ :=
    IsClopen.eq_univ ⟨hc',isOpen_iUnion ho⟩ ⟨x,mem_iUnion.mpr ⟨0,hx⟩⟩
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover U ho hu.ge hm.directed_le
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (T.adj^[n] g).continuous.continuousOn
  exact ⟨n,T.adj^[n] g z,hn (mem_univ z),fun y => hz (mem_univ y)⟩

omit [BorelSpace X] [IsFiniteMeasure σ] [σ.IsOpenPosMeasure] [CompactSpace X] in
theorem bump :
    ∃ b : C(X,ℝ), 0 ≤ b ∧ (∃ x, 0 < b x) ∧ ∃ d > (0:ℝ), ∀ x y, d*b x*b y ≤ T.k x y := by
  obtain ⟨r,hr,c,hc,h⟩ := T.minor
  obtain ⟨p⟩ : Nonempty X := inferInstance
  let b : C(X,ℝ) := ⟨fun x => max 0 (1 - 2 * dist x p / r),by fun_prop⟩
  have hb : 0 ≤ b := fun _ => le_max_left _ _
  have hb' (x) : b x ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (div_nonneg (by positivity) hr.le))
  have hs (x) (hx : 0 < b x) : dist x p < r/2 := by
    change 0 < max (0:ℝ) (1 - 2*dist x p/r) at hx
    have hu := sub_pos.mp ((lt_max_iff.mp hx).resolve_left (lt_irrefl _))
    rw [div_lt_iff₀ hr] at hu
    linarith
  refine ⟨b,hb,⟨p,by simp [b]⟩,c,hc,fun x y => ?_⟩
  rcases (show 0 ≤ b x from hb x).eq_or_lt with he|hx
  · rw [← he,mul_zero,zero_mul]
    exact T.nonneg x y
  rcases (show 0 ≤ b y from hb y).eq_or_lt with he|hy
  · rw [← he,mul_zero]
    exact T.nonneg x y
  have hd : dist x y < r := by
    have hm := dist_triangle x p y
    rw [dist_comm p y] at hm
    linarith [hs x hx,hs y hy]
  exact ((mul_le_of_le_one_right (mul_nonneg hc.le hx.le) (hb' y)).trans
    (mul_le_of_le_one_right hc.le (hb' x))).trans (h _ _ hd)

theorem minorization :
    ∃ n : ℕ, ∃ B : C(X,ℝ), 0 < (∫ x, B x ∂σ) ∧
      ∀ f : C(X,ℝ), 0 ≤ f → ∀ x, B x * (∫ y, f y ∂σ) ≤ T.run^[n] f x := by
  obtain ⟨b,hb,⟨p,hp⟩,d,hd,h⟩ := T.bump
  obtain ⟨n,a,ha,he⟩ := T.spread hb hp
  let B : C(X,ℝ) := (a*d) • b
  have hb' (x) : 0 ≤ b x := hb x
  have hi (f : C(X,ℝ)) : Integrable f σ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨n+1,B,?_,?_⟩
  · exact integral_pos_of_integrable_nonneg_ne_zero (x := p) B.continuous (hi B)
      (fun x => mul_nonneg (mul_pos ha hd).le (hb' x)) (mul_pos (mul_pos ha hd) hp).ne'
  intro f hf x
  rw [Function.iterate_succ_apply',run_apply]
  let u := T.run^[n] f
  have hn (y) : 0 ≤ u y := T.iter_nonneg hf n y
  have hh : Integrable (fun y => u y * b y) σ := hi (u*b)
  have hj : Integrable (fun y => T.adj^[n] b y * f y) σ := hi (T.adj^[n] b*f)
  have hg := integral_mono ((hi f).const_mul a) hj (fun y =>
    mul_le_mul_of_nonneg_right (he y) (show 0 ≤ f y from hf y))
  rw [integral_const_mul,← T.iter_duality f b n] at hg
  calc
    _ = (d*b x) * (a * (∫ y, f y ∂σ)) := by simp [B]; ring
    _ ≤ (d*b x) * (∫ y, u y * b y ∂σ) :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg hd.le (hb' x))
    _ ≤ _ := by
      rw [← integral_const_mul]
      refine integral_mono (hh.const_mul _) (T.row x u) (fun y => ?_)
      dsimp only
      rw [mul_comm (u y),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x y) (hn y)

omit [ConnectedSpace X] [σ.IsOpenPosMeasure] in
theorem iter_add (f g : C(X,ℝ)) (n : ℕ) :
    T.run^[n] (f+g) = T.run^[n] f + T.run^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,T.run_add]

theorem contraction :
    ∃ n : ℕ, ∃ δ > (0:ℝ), ∀ f : C(X,ℝ), (∫ y, f y ∂σ) = 0 →
      total σ (T.run^[n] f) ≤ total σ f - δ * total σ f := by
  obtain ⟨n,B,hB,h⟩ := T.minorization
  refine ⟨n,_,hB,?_⟩
  intro f hf
  let a : C(X,ℝ) := ⟨fun y => |f y|,f.continuous.abs⟩
  have hi (f : C(X,ℝ)) : Integrable f σ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x) : |T.run^[n] f x| ≤ T.run^[n] a x - B x * (∫ y, a y ∂σ) := by
    have h₁ := h (a+f) (fun z => by exact neg_le_iff_add_nonneg.mp (neg_le_abs (f z))) x
    have h₂ := h (a-f) (fun z => sub_nonneg.mpr (le_abs_self (f z))) x
    simp only [T.iter_add,T.iter_sub,ContinuousMap.add_apply,ContinuousMap.sub_apply,
      integral_add (hi a) (hi f),integral_sub (hi a) (hi f),hf,add_zero,sub_zero] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  refine (integral_mono ((hi (T.run^[n] f)).abs)
    ((hi (T.run^[n] a)).sub ((hi B).mul_const _)) he).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (hi _) ((hi B).mul_const _),integral_mul_const,T.iter_balance]
  exact le_rfl

theorem summable_drop {a : ℕ → ℝ} {δ : ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ)
    (hd : 0 < δ) (h : ∀ i, a (n+i) ≤ a i - δ*a i) : Summable a := by
  apply summable_of_sum_range_le (c := (∑ i ∈ Finset.range n, a i)/δ) ha
  intro m
  have he := Finset.sum_range_add a n m
  have hg := Finset.sum_range_add a m n
  rw [add_comm n m] at he
  have hu := Finset.sum_le_sum (s := Finset.range m) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hu
  have hz : 0 ≤ ∑ i ∈ Finset.range n, a (m+i) := Finset.sum_nonneg (fun _ _ => ha _)
  rw [le_div_iff₀ hd,mul_comm]
  linarith only [he,hg,hu,hz]

theorem summable_iter {f : C(X,ℝ)} (hf : (∫ x, f x ∂σ) = 0) :
    Summable fun n => T.run^[n] f := by
  obtain ⟨n,δ,hδ,h⟩ := T.contraction
  have hs : Summable (fun i => total σ (T.run^[i] f)) := by
    apply summable_drop (fun i => total_nonneg _ _) n hδ
    intro i
    rw [Function.iterate_add_apply]
    exact h _ ((T.iter_balance f i).trans hf)
  obtain ⟨A,hA,ha⟩ := T.bound
  rw [← summable_nat_add_iff 1]
  exact (hs.mul_left A).of_norm_bounded fun i => by
    rw [Function.iterate_succ_apply']
    exact T.run_bound hA ha _

theorem solve {f : C(X,ℝ)} (hf : (∫ x, f x ∂σ) = 0) :
    ∃ h : C(X,ℝ), h - T.run h = f := by
  have hs := T.summable_iter hf
  let a (i : ℕ) := T.run^[i] f
  let u := ∑' i, a i
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 u) :=
    hs.hasSum.tendsto_sum_nat
  have he (n : ℕ) :
      ∑ i ∈ Finset.range n, a (i+1) = T.run (∑ i ∈ Finset.range n, a i) := by
    induction n with
    | zero =>
      ext x
      simp [T.run_apply]
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,T.run_add,ih]
      simp only [a,Function.iterate_succ_apply']
  have ht' := (summable_nat_add_iff (f := a) 1).mpr hs
  have hh : (∑' i, a (i+1)) = T.run u :=
    tendsto_nhds_unique ht'.hasSum.tendsto_sum_nat
      (((T.continuous_run.tendsto _).comp ht).congr' (Eventually.of_forall fun n => (he n).symm))
  refine ⟨u,?_⟩
  exact sub_eq_iff_eq_add.mpr ((show u = a 0 + ∑' i, a (i+1) from hs.tsum_eq_zero_add).trans
    (congrArg (f+·) hh))

end Transition

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
