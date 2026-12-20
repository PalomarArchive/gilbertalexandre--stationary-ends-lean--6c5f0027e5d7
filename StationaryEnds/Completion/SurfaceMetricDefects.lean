module

public import StationaryEnds.Completion.SurfaceMetricQuotient

/-!
# Diagonal order of the two intrinsic radial defects

Both the kernel and its transpose need first derivatives. The trace
defect is quadratic in the chord. For the squared-gradient defect the
Cartesian expansion exhibits a sum of products of two quadratic factors.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} (C : MetricConnection g)
  {f : E3 → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {v : PairSpace → E3}

theorem Joint.left {u : E3 → V} (h : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) :
    Joint S (fun p => u p.1) :=
  fun x hx _ _ => ((h x hx).comp (f := Prod.fst) _ contDiffAt_fst).of_le (by simp)

theorem Joint.const (v : V) : Joint S (fun _ => v) := fun _ _ _ _ => contDiffAt_const

theorem drift_short (h : Joint S v) :
    Short S (fun p => drift C p.1 p.2 (v p)) := by
  have hd := delta_thin S
  have hr := remainder_short (h := g) (S := S) fun _ _ => C.smooth.contDiffAt
  have hΓ := Joint.left (u := C.Γ) (S := S) fun _ _ => C.smoothΓ.contDiffAt
  have hg := Joint.left (u := g) (S := S) fun _ _ => C.smooth.contDiffAt
  exact (((hr.apply h).apply hd.smooth).sub
    ((((hd.pair hΓ).apply hd).eval hg).apply h)).div 2

variable {C}

theorem MetricLevel.normal_short (G : MetricLevel C f S) :
    Short S (fun p => normalDrift C f p.1 p.2) := by
  have hn := Joint.left (S := S) (u := C.normalized f)
    (fun x hx => C.normalized_smooth (G.smoothLevel x hx) (G.positive x hx))
  have he := Joint.left (S := S) (u := fun x => (C.gradientSq f x)⁻¹)
    (fun x hx => (C.gradientSq_smooth (G.smoothLevel x hx)).inv (G.positive x hx).ne')
  exact ((remainder_short G.smoothLevel).lmul he).add (drift_short C hn)

theorem MetricLevel.trace_short (G : MetricLevel C f S) :
    Short S (fun p => radialTrace C f p.1 p.2) := by
  unfold radialTrace
  apply Short.sum
  intro i
  apply Short.sum
  intro j
  have hd := delta_thin S
  have hΓ := Joint.left (u := fun x => C.Γ x (ev i) (ev j)) (S := S)
    (fun _ _ => (C.smoothΓ.contDiffAt.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hh := Joint.left (u := fun x => C.hessian f x (ev i) (ev j)) (S := S)
    (fun x hx => (C.smooth.contDiffAt.clm_apply
      ((C.covAlong_smooth (C.gradient_smooth (G.smoothLevel x hx)) (ev i)))).clm_apply
        contDiffAt_const)
  have hr := remainder_short (h := g) (S := S) fun _ _ => C.smooth.contDiffAt
  have h₂ := Joint.left
    (u := fun x => fderiv ℝ (fderiv ℝ g) x (ev i) (ev j)) (S := S)
    (fun _ _ => (((C.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).contDiffAt.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hw := Joint.left (u := fun x => symbol C f x i j) (S := S)
    (fun x hx => G.symbol_smooth C f hx i j)
  exact ((((drift_short C hΓ).add (G.normal_short.lmul hh)).sub
    (((hr.apply (Joint.const (ev i))).apply (Joint.const (ev j))).div 2)).sub
    (((hd.pair h₂).apply hd).div 4)).lmul hw

theorem MetricLevel.square_joint (G : MetricLevel C f S) :
    Joint S (fun p => radialSquare C f p.1 p.2) := by
  have hd := (delta_thin S).smooth
  have hg := Joint.left (S := S) (u := C.gradientSq f)
    (fun x hx => C.gradientSq_smooth (G.smoothLevel x hx))
  have hr := remainder_short (h := g) (S := S) fun _ _ => C.smooth.contDiffAt
  intro x hx y hy
  exact (((hg x hx y hy).mul ((G.normal_short.smooth x hx y hy).pow 2)).sub
    (ContDiffAt.sum fun i _ =>
      ((drift_short C (S := S) (Joint.const (ev i))).smooth x hx y hy).mul
        ((drift_short C (S := S) (Joint.left (u := dualAxis C i)
          (fun _ _ => (dualAxis_smooth C i).contDiffAt))).smooth x hx y hy))).sub
            ((((hr.apply hd).apply hd).smooth x hx y hy).div_const _)

/-- A finite sum of products vanishing quadratically in each factor. -/
inductive Fourth (S : Set E3) : (PairSpace → ℝ) → Prop where
  | mul {a b} : Short S a → Short S b → Fourth S (fun p => a p*b p)
  | sub {a b} : Fourth S a → Fourth S b → Fourth S (fun p => a p-b p)
  | div {a} (b : ℝ) : Fourth S a → Fourth S (fun p => a p/b)
  | sum {a : Fin 3 → PairSpace → ℝ} : (∀ i, Fourth S (a i)) → Fourth S (fun p => ∑ i, a i p)

variable {a : PairSpace → ℝ}

theorem Fourth.flip (h : Fourth S a) : Fourth S (fun p => a p.swap) := by
  induction h with
  | mul h k => exact .mul h.flip k.flip
  | sub _ _ h k => exact .sub h k
  | div b _ h => exact .div b h
  | sum _ h => exact .sum h

theorem Fourth.divide (h : Fourth S a) (C : MetricConnection g)
    {N : E3 → E3} (G : Embedded S N) :
    Tame S N (fun t x y => a (x,y)/(spanSq g x y+t)^2) := by
  induction h with
  | mul h k => simpa only [div_mul_div_comm,← sq] using (h.divide C G).mul (k.divide C G)
  | sub _ _ h k => simpa only [← sub_div] using h.sub k
  | div b _ h => simpa only [div_right_comm _ _ b] using h.div b
  | sum _ h => simpa only [Finset.sum_div] using Tame.finset Finset.univ h

theorem Thin.mul {a b : PairSpace → ℝ} (h : Thin S a) (k : Thin S b) :
    Short S (fun p => a p * b p) where
  smooth := fun x hx y hy => (h.smooth x hx y hy).mul (k.smooth x hx y hy)
  vanish := fun x hx => by rw [h.vanish x hx,zero_mul]
  flat := fun x hx => by
    simpa only [h.vanish x hx,k.vanish x hx,zero_smul,add_zero] using
      (((h.smooth x hx x hx).differentiableAt (by simp)).hasFDerivAt.fun_mul
        ((k.smooth x hx x hx).differentiableAt (by simp)).hasFDerivAt)

theorem MetricLevel.square_fourth (G : MetricLevel C f S) :
    Fourth S (fun p => radialSquare C f p.1 p.2) := by
  have hg := Joint.left (S := S) (u := C.gradientSq f)
    (fun x hx => C.gradientSq_smooth (G.smoothLevel x hx))
  have hr := remainder_short (h := g) (S := S) fun _ _ => C.smooth.contDiffAt
  have hd (i : Fin 3) : Thin S (fun p => (p.1 - p.2) i) :=
    (delta_thin S).pair (Joint.const (EuclideanSpace.proj i : E3 →L[ℝ] ℝ))
  unfold radialSquare
  refine Fourth.sub (Fourth.sub ?_ ?_) (Fourth.div 2 ?_)
  · simp only [sq,← mul_assoc]
    exact .mul (G.normal_short.lmul hg) G.normal_short
  · exact .sum fun i => .mul (drift_short C (Joint.const (ev i)))
      (drift_short C (Joint.left (u := dualAxis C i) (fun _ _ => (dualAxis_smooth C i).contDiffAt)))
  · have he (p : PairSpace) :
        remainder g p.1 p.2 (p.1-p.2) (p.1-p.2) =
        ∑ i, ∑ j, (p.1-p.2) i * (p.1-p.2) j * remainder g p.1 p.2 (ev i) (ev j) :=
      (contract_bilinear (remainder g p.1 p.2) _ _).symm
    simp only [he]
    exact .sum fun i => .sum fun j => .mul ((hd i).mul (hd j))
      ((hr.apply (Joint.const (ev i))).apply (Joint.const (ev j)))

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
