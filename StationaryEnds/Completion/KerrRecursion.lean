module

public import StationaryEnds.Completion.KerrConformal

/-!
# The Geroch–Hansen symbols restricted to the diagonal

The geodesic derivative of each homogeneous tensor symbol differs from
the Euler derivative on the diagonal by its degree term and an explicit
analytic trace. This gives a scalar recursion in the quotient by traces.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Hansen Full4D CanonicalJets

def lifted (μ a : ℝ) (f : Profile) :=
  P (G (radial μ a) (logarithm μ a)) (I (radial μ a) (logarithm μ a)) (fun _ => f)

/-- Contract the actual Geroch–Hansen tensor at the evaluation point
with the radial vector once for every index. -/
def contracted (μ a : ℝ) (f : Profile) (n : ℕ) := atDiagonal (lifted μ a f n)

def correctionTerm (μ a : ℝ) (f : Profile) (n : ℕ) (x : Point) :=
  radialError (radial μ a) (logarithm μ a) (lifted μ a f n) x

variable {μ a : ℝ} {f : Profile} {x : Point} (n : ℕ)

theorem constant_regular (hf : AnalyticAt ℝ f x) :
    Hansen.Regular (fun _ => f) (phasePoint x).1 :=
  hf.comp (f:=@Prod.snd ℝ Point) (ContDiffAt.analyticAt (by fun_prop))

theorem lifted_an (h : Regular μ a x) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (lifted μ a f n) (phasePoint x) :=
  ((Good.data h).moment (constant_regular hf) n).symbol_an

theorem contracted_an (μ a : ℝ) (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (contracted μ a f n) 0 :=
  (lifted_an n (regular μ a) hf).comp phasePoint_an

theorem correction_an (μ a : ℝ) (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (correctionTerm μ a f n) 0 :=
  error_analytic (regular μ a) (lifted_an n (regular μ a) hf)

theorem contracted_step (h : Regular μ a x) (hf : AnalyticAt ℝ f x) :
    contracted μ a f (n+1) x =
      (eulerF (contracted μ a f n) x -
        (n * (1 + 2 * eulerF (logarithm μ a) x)) * contracted μ a f n x -
        ghCoef n * curvatureTerm μ a x * contracted μ a f (n-1) x) +
        sqR x * correctionTerm μ a f n x := by
  let g := G (radial μ a) (logarithm μ a)
  let k := I (radial μ a) (logarithm μ a)
  have hd := radial_symbol_step h (radial_spray μ a x (Good.invertible h)) (radial_square μ a x)
    ((Good.data h).moment (constant_regular hf) n)
  have hp := P_step (z:=phasePoint x) (Good.data h) (constant_regular hf) n
  change contracted μ a f (n+1) x = D g k (lifted μ a f n) (phasePoint x) -
    ghCoef n * curvatureTerm μ a x * contracted μ a f (n-1) x at hp
  change D g k (lifted μ a f n) (phasePoint x) =
    (eulerF (contracted μ a f n) x - (n * (1 + 2 * eulerF (logarithm μ a) x)) *
      contracted μ a f n x) + sqR x * correctionTerm μ a f n x at hd
  rw [hp,hd]
  ring

def step (a : ℝ) (n : ℕ) (X Y : Profile) (x : Point) : ℝ :=
  eulerF X x - (n * (1 + 2 * rate a x)) * X x -
      ghCoef n * (4 * (frequency a x)^2) * Y x

theorem initial (μ a : ℝ) (f : Profile) : contracted μ a f 0 = f := by
  change cfun (fun _ : Fin 0 → Fin 3 => f) = f
  exact cfun_const f

theorem step_trace {X Y : Profile}
    (hf : AnalyticAt ℝ f 0)
    (hX : TraceEq (contracted μ a f n) X)
    (hY : TraceEq (contracted μ a f (n-1)) Y) :
    TraceEq (contracted μ a f (n+1)) (step a n X Y) := by
  have ht := (TraceEq.const (n:ℝ)).mul ((TraceEq.const 1).add
    ((TraceEq.const 2).mul (log_rate μ a)))
  have hs := (hX.euler.sub (ht.mul hX)).sub
    (((TraceEq.const (ghCoef n)).mul (curvature_trace μ a)).mul hY)
  refine (TraceEq.of_remainder hs.left (correction_an n μ a hf) ?_).trans hs
  filter_upwards [regular_near μ a,hf.eventually_analyticAt] with x h hf'
  exact contracted_step n h hf'

end

end StationaryEnds.Kerr
