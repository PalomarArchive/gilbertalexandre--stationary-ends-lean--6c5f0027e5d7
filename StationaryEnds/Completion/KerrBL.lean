module

public import StationaryEnds.Completion.KerrMoments
public import StationaryEnds.PhysicalClassification

/-!
# The Boyer–Lindquist orbit fields

The diagonal three-metric, shift, lapse and twist potential in the chart
`(r, cos θ, φ)`. The domain is the stationary part of this chart.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Punctured

namespace BL

/-- Boyer–Lindquist coordinates here are `(r, cos θ, φ)`. -/
def d (μ a : ℝ) (x : Point) := x 0 ^ 2 - 2 * μ * x 0 + a ^ 2
def l (x : Point) := 1 - x 1 ^ 2
def h (μ a : ℝ) (x : Point) := x 0 ^ 2 - 2 * μ * x 0 + a ^ 2 * x 1 ^ 2
def q (a : ℝ) (x : Point) := x 0 ^ 2 + a ^ 2 * x 1 ^ 2

def lapse (μ a : ℝ) (x : Point) := h μ a x / q a x
def twist (μ a : ℝ) (x : Point) := 2 * μ * a * x 1 / q a x
def shift (μ a : ℝ) (x : Point) : Point := ![0,0,2*μ*a*x 0*l x/h μ a x]
def orbit (μ a : ℝ) (x : Point) : Eikonal.Mat :=
  Matrix.diagonal ![h μ a x/d μ a x,h μ a x/l x,d μ a x*l x]
def dual (μ a : ℝ) (x : Point) : Eikonal.Mat :=
  Matrix.diagonal ![d μ a x/h μ a x,l x/h μ a x,1/(d μ a x*l x)]
def fields (μ a : ℝ) : Fields := ⟨orbit μ a,dual μ a,lapse μ a,twist μ a⟩

structure Domain (μ a : ℝ) (x : Point) : Prop where
  hd : 0 < d μ a x
  hl : 0 < l x
  hh : 0 < h μ a x
  hq : 0 < q a x

variable {μ a : ℝ} {x : Point}

@[fun_prop] theorem smooth_d (μ a : ℝ) (x : Point) : ContDiffAt ℝ ∞ (d μ a) x := by
  unfold d
  fun_prop

@[fun_prop] theorem smooth_l (x : Point) : ContDiffAt ℝ ∞ l x := by
  unfold l
  fun_prop

@[fun_prop] theorem smooth_h (μ a : ℝ) (x : Point) : ContDiffAt ℝ ∞ (h μ a) x := by
  unfold h
  fun_prop

@[fun_prop] theorem smooth_q (a : ℝ) (x : Point) : ContDiffAt ℝ ∞ (q a) x := by
  unfold q
  fun_prop

theorem Domain.near (H : Domain μ a x) : ∀ᶠ z in 𝓝 x, Domain μ a z := by
  filter_upwards [((smooth_d μ a x).continuousAt.eventually (lt_mem_nhds H.hd)),
    ((smooth_l x).continuousAt.eventually (lt_mem_nhds H.hl)),
    ((smooth_h μ a x).continuousAt.eventually (lt_mem_nhds H.hh)),
    ((smooth_q a x).continuousAt.eventually (lt_mem_nhds H.hq))] with y hy hz hu hv
  exact ⟨hy,hz,hu,hv⟩

theorem Domain.v (H : Domain μ a x) : 0 < lapse μ a x := div_pos H.hh H.hq

theorem Domain.smooth_v (H : Domain μ a x) : ContDiffAt ℝ ∞ (lapse μ a) x :=
  (smooth_h μ a x).div (smooth_q a x) H.hq.ne'

theorem Domain.smooth_w (H : Domain μ a x) : ContDiffAt ℝ ∞ (twist μ a) x :=
  ContDiffAt.div (f:=fun z : Point => 2*μ*a*z 1) (by fun_prop) (smooth_q a x) H.hq.ne'

theorem Domain.smooth_shift (H : Domain μ a x) : ContDiffAt ℝ ∞ (shift μ a) x := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [shift] <;> try exact contDiffAt_const
  exact ContDiffAt.div (f:=fun z : Point => 2*μ*a*z 0*l z) (by fun_prop) (smooth_h μ a x) H.hh.ne'

theorem Domain.positive (H : Domain μ a x) : (orbit μ a x).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact div_pos H.hh H.hd
  · exact div_pos H.hh H.hl
  · exact mul_pos H.hd H.hl

theorem Domain.determinant (H : Domain μ a x) : (orbit μ a x).det = h μ a x ^ 2 := by
  rw [orbit,det_diagonal,Fin.prod_univ_three]
  simp
  field_simp [H.hd.ne',H.hl.ne']

theorem Domain.metric (H : Domain μ a x) : MetricC3 (orbit μ a) (dual μ a) x := by
  have ho : ∀ i, ContDiffAt ℝ ∞ (fun z => ![h μ a z/d μ a z,h μ a z/l z,d μ a z*l z] i) x := by
    intro i
    fin_cases i
    · exact (smooth_h μ a x).div (smooth_d μ a x) H.hd.ne'
    · exact (smooth_h μ a x).div (smooth_l x) H.hl.ne'
    · exact (smooth_d μ a x).mul (smooth_l x)
  have hi : ∀ i, ContDiffAt ℝ ∞ (fun z => ![d μ a z/h μ a z,l z/h μ a z,1/(d μ a z*l z)] i) x := by
    intro i
    fin_cases i
    · exact (smooth_d μ a x).div (smooth_h μ a x) H.hh.ne'
    · exact (smooth_l x).div (smooth_h μ a x) H.hh.ne'
    · exact contDiffAt_const.div ((smooth_d μ a x).mul (smooth_l x)) (mul_pos H.hd H.hl).ne'
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      simpa [orbit] using (ho i).of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)
    · simp [orbit,diagonal_apply_ne _ hij]
      exact contDiffAt_const
  · intro i j
    by_cases hij : i = j
    · subst j
      simpa [dual] using (hi i).of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)
    · simp [dual,diagonal_apply_ne _ hij]
      exact contDiffAt_const
  · filter_upwards [H.near] with y hy
    rw [orbit,dual,diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp <;> field_simp [hy.hd.ne',hy.hl.ne',hy.hh.ne']
  · simp [orbit]

theorem pd_quot {f g : Profile} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hn : g x ≠ 0) (i : Fin 3) :
    pd i (fun y => f y / g y) x = (pd i f x * g x - f x * pd i g x) / g x ^ 2 := by
  simp only [div_eq_mul_inv]
  rw [pd_mul (g:=fun y => (g y)⁻¹) hf (hg.inv hn),pd_inv_fun hg hn]
  field_simp
  ring

theorem pd_d (μ a : ℝ) (x : Point) (i : Fin 3) :
    pd i (d μ a) x = ![2*(x 0-μ),0,0] i := by
  unfold d
  simp (disch:=fun_prop) only [pd_add,pd_sq,pd_sub,pd_mul,pd_const_fun,pd_coord]
  fin_cases i <;> simp
  ring

theorem pd_h (μ a : ℝ) (x : Point) (i : Fin 3) :
    pd i (h μ a) x = ![2*(x 0-μ),2*a^2*x 1,0] i := by
  unfold h
  simp (disch:=fun_prop) only [pd_add,pd_sq,pd_sub,pd_mul,pd_const_fun,pd_coord]
  fin_cases i <;> simp <;> ring

theorem pd_q (a : ℝ) (x : Point) (i : Fin 3) :
    pd i (q a) x = ![2*x 0,2*a^2*x 1,0] i := by
  unfold q
  simp (disch:=fun_prop) only [pd_add,pd_sq,pd_mul,pd_const_fun,pd_coord]
  fin_cases i <;> simp
  ring

theorem pd_l (x : Point) (i : Fin 3) :
    pd i l x = ![0,-2*x 1,0] i := by
  unfold l
  simp (disch:=fun_prop) only [pd_sq,pd_sub,pd_const_fun,pd_coord]
  fin_cases i <;> simp

end BL

end

end StationaryEnds.Kerr
