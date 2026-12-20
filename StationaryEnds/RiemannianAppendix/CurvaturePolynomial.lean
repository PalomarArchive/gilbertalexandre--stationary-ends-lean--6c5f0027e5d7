module

public import StationaryEnds.RiemannianAppendix.JetPolynomial

/-!
# Curvature as a quadratic polynomial in the Ernst coframe

Raising both entries with the orthonormal frame turns the dimension
three curvature identity into a finite algebraic relation. Repeated
horizontal derivatives therefore preserve the two-factor count.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {g : E3 → Bil3} (C : MetricConnection g)
    {f h : Field} {z : State} {i j k : Index}

open Completion.Coupled.Ernst

variable {v w : E3 → ℝ}

def curvatureArray (z : State) (k l i j : Index) := R C i j l k z

def P (i j : Index) (z : State) :=
  C.ricciPair z.1 (column j z) (column i z) -
    (if i = j then (∑ a, C.ricciPair z.1 (column a z) (column a z)) / 4 else 0)

theorem contraction (hz : regular g z) (i j : Index) :
    mixRic (curvatureArray C z) i j = C.ricciPair z.1 (column j z) (column i z) := by
  rw [C.ricciPair_frame _ _ hz,mixRic]
  exact Finset.sum_congr rfl fun _ _ => C.symm _ _ _

theorem schouten (hz : regular g z) (i j : Index) :
    mixSchouten (curvatureArray C z) i j = P C i j z := by
  simp only [mixSchouten,mixScal,contraction C hz,P]


theorem smooth_R (i j b a : Index) : ContDiff ℝ ∞ (R C i j b a) := by
  have hd := (C.smoothΓ.fderiv_right (m:=∞) (by simp)).comp (contDiff_fst (F:=Frame))
  have hg := C.smoothΓ.comp (contDiff_fst (F:=Frame))
  have hc (i j : Index) :=
    ((hd.clm_apply (smooth_column i)).clm_apply (smooth_column j)).clm_apply (smooth_column b)
  have hp (i j : Index) := (hg.clm_apply (smooth_column i)).clm_apply
    ((hg.clm_apply (smooth_column j)).clm_apply (smooth_column b))
  exact ((C.smooth.comp contDiff_fst).clm_apply (smooth_column a)).clm_apply
    ((((hc i j).sub (hc j i)).add (hp i j)).sub (hp j i))

theorem riemann_identity (hz : regular g z) (i j l k : Index) :
    R C i j l k z = (if k=i then P C l j z else 0) + (if l=j then P C k i z else 0)
      - (if k=j then P C l i z else 0) - (if l=i then P C k j z else 0) := by
  simp only [← schouten C hz]
  apply weyl3_mixed (curvatureArray C z) _ _ k l i j
  · intro a b u t
    unfold curvatureArray R
    rw [C.symm _ (column b z)]
    exact eq_neg_of_add_eq_zero_left (C.skew _ _ _ _ _)
  · intro a b u t
    unfold curvatureArray R
    rw [C.curvature_swap,map_neg]

namespace Poly

theorem curvature (C : MetricConnection g) (v w : E3 → ℝ) (i j l k : Index) :
    Poly C v w 0 2 (R C i j l k) := by
  have hp (a b : Index) := (ricci C v w b a).sub
    (((sum fun c => ricci C v w c c).div 4).gate (a=b))
  have h := ((((hp l j).gate (k=i)).add ((hp k i).gate (l=j))).sub
    ((hp l i).gate (k=j))).sub ((hp k j).gate (l=i))
  apply h.congr (fun _ _ => (smooth_R C i j l k).contDiffAt)
  intro z ho hz
  rw [riemann_identity C hz]
  simp only [P,ricci_components C ho.here]

theorem word {n p : ℕ} {C : MetricConnection g} (hf : Poly C v w n p f)
    (m : ℕ) (q : Word m) : Poly C v w (n+m) p (wordD C m q f) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact (ih (Fin.tail q)).derivative _

end Poly

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
