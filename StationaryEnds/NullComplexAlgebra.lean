module

public import StationaryEnds.NullHermitianBlocks

/-!
# The complex graded ℓ¹ algebra

Complexify the real trace-free algebra and sum the Hermitian norms
across ranks. The product constant is one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

/-- Complex trace-free tensor sequences with summable Hermitian norms. -/
def ComplexSTF : Type := QuadraticAlgebra STFAlg (-1) 0

namespace ComplexSTF

instance : CommRing ComplexSTF :=
  inferInstanceAs (CommRing (QuadraticAlgebra STFAlg (-1) 0))

def re (x : ComplexSTF) : STFAlg := QuadraticAlgebra.re x
def im (x : ComplexSTF) : STFAlg := QuadraticAlgebra.im x
def pair (a b : STFAlg) : ComplexSTF := QuadraticAlgebra.mk a b

@[ext] lemma ext {x y : ComplexSTF} (hr : x.re = y.re) (hi : x.im = y.im) :
    x = y := QuadraticAlgebra.ext hr hi

@[simp] lemma pair_re (a b : STFAlg) : (pair a b).re = a := rfl
@[simp] lemma pair_im (a b : STFAlg) : (pair a b).im = b := rfl
@[simp] lemma zero_re : (0 : ComplexSTF).re = 0 := rfl
@[simp] lemma zero_im : (0 : ComplexSTF).im = 0 := rfl
@[simp] lemma one_re : (1 : ComplexSTF).re = 1 := rfl
@[simp] lemma one_im : (1 : ComplexSTF).im = 0 := rfl
@[simp] lemma add_re (x y : ComplexSTF) : (x+y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : ComplexSTF) : (x+y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : ComplexSTF) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : ComplexSTF) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : ComplexSTF) : (x-y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : ComplexSTF) : (x-y).im = x.im - y.im := rfl

lemma mul_re (x y : ComplexSTF) : (x*y).re = x.re * y.re - x.im * y.im := by
  change x.re * y.re + -1 * x.im * y.im = _
  ring

lemma mul_im (x y : ComplexSTF) : (x*y).im = x.re * y.im + x.im * y.re := by
  change x.re * y.im + x.im * y.re + 0 * x.im * y.im = _
  ring

def block (x : ComplexSTF) (k : ℕ) : ℝ :=
  HermitianBlocks.size (x.re.cmp k) (x.im.cmp k)

lemma block_nonneg (x : ComplexSTF) (k : ℕ) : 0 ≤ x.block k :=
  HermitianBlocks.nonneg _ _

lemma block_summable (x : ComplexSTF) : Summable x.block :=
  Summable.of_nonneg_of_le x.block_nonneg (fun _ => HermitianBlocks.le _ _)
    (x.re.summable_norm.add x.im.summable_norm)

lemma block_abs (x : ComplexSTF) : Summable (fun k => ‖x.block k‖) :=
  x.block_summable.congr (fun k => (Real.norm_of_nonneg (x.block_nonneg k)).symm)

lemma re_bound (x : ComplexSTF) : ‖x.re‖ ≤ ∑' k, x.block k := by
  rw [STFAlg.norm_eq_tsum]
  exact x.re.summable_norm.tsum_le_tsum (fun _ => HermitianBlocks.left _ _) x.block_summable

lemma im_bound (x : ComplexSTF) : ‖x.im‖ ≤ ∑' k, x.block k := by
  rw [STFAlg.norm_eq_tsum]
  exact x.im.summable_norm.tsum_le_tsum (fun _ => HermitianBlocks.right _ _) x.block_summable

lemma bound (x : ComplexSTF) : ∑' k, x.block k ≤ ‖x.re‖ + ‖x.im‖ := by
  rw [STFAlg.norm_eq_tsum,STFAlg.norm_eq_tsum,
    ← x.re.summable_norm.tsum_add x.im.summable_norm]
  exact x.block_summable.tsum_le_tsum (fun _ => HermitianBlocks.le _ _)
    (x.re.summable_norm.add x.im.summable_norm)

lemma block_mul (x y : ComplexSTF) (n : ℕ) :
    (x*y).block n ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, x.block p.1 * y.block p.2 := by
  simp only [block,mul_re,mul_im,STFAlg.cmp_sub,STFAlg.cmp_add,STFAlg.cmp_mul,
    gmul_eq_sum_gstf,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact (HermitianBlocks.finset _ _ _).trans
    (Finset.sum_le_sum (fun p _ => HermitianBlocks.homogeneous _ _ _ _ _))

def hermitian : RingNorm ComplexSTF where
  toFun x := ∑' k, x.block k
  map_zero' := by simp [block,HermitianBlocks.real]
  add_le' x y := by
    rw [← x.block_summable.tsum_add y.block_summable]
    refine (x+y).block_summable.tsum_le_tsum (fun k => ?_)
      (x.block_summable.add y.block_summable)
    exact HermitianBlocks.add _ _ _ _
  neg' x := by
    apply tsum_congr
    intro k
    simp only [block,neg_re,neg_im,STFAlg.cmp_neg,HermitianBlocks.neg]
  mul_le' x y := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := x.block) (g := y.block) x.block_abs y.block_abs]
    exact (x*y).block_summable.tsum_le_tsum (block_mul x y)
      (summable_norm_sum_mul_antidiagonal_of_summable_norm
        (f := x.block) (g := y.block) x.block_abs y.block_abs).of_norm
  eq_zero_of_map_eq_zero' x hx := ext
    (norm_eq_zero.mp (le_antisymm (x.re_bound.trans_eq hx) (norm_nonneg _)))
    (norm_eq_zero.mp (le_antisymm (x.im_bound.trans_eq hx) (norm_nonneg _)))

instance : NormedCommRing ComplexSTF :=
  { hermitian.toNormedRing, (inferInstance : CommRing ComplexSTF) with }

lemma norm_eq (x : ComplexSTF) : ‖x‖ = ∑' n, x.block n := rfl

lemma norm_re (x : ComplexSTF) : ‖x.re‖ ≤ ‖x‖ := x.re_bound
lemma norm_im (x : ComplexSTF) : ‖x.im‖ ≤ ‖x‖ := x.im_bound

lemma norm_pair (x : STFAlg) : ‖pair x 0‖ = ‖x‖ := by
  simp only [norm_eq,STFAlg.norm_eq_tsum,block,pair_re,pair_im,STFAlg.cmp_zero,
    HermitianBlocks.real]

instance : NormOneClass ComplexSTF := ⟨(norm_pair 1).trans norm_one⟩

instance : CompleteSpace ComplexSTF := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro v hv
  have hc (p : ComplexSTF → STFAlg) (hp : ∀ x y, dist (p x) (p y) ≤ dist x y) :
      CauchySeq (fun n => p (v n)) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hv ε hε
    exact ⟨N,fun n hn => (hp _ _).trans_lt (hN n hn)⟩
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hc re (fun x y => by
    rw [dist_eq_norm,dist_eq_norm,← sub_re]; exact norm_re _))
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (hc im (fun x y => by
    rw [dist_eq_norm,dist_eq_norm,← sub_im]; exact norm_im _))
  refine ⟨pair a b,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp ha).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hb)
  rw [zero_add] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => bound (v n - pair a b)) h

end ComplexSTF

end StationaryEnds
