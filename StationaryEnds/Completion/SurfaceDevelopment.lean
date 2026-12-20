module

public import StationaryEnds.Completion.SurfaceHorizontal

/-!
# Flatness gives a developing action

The bracket of the horizontal lifts has vanishing base part by
torsion freeness. Its vertical part is the difference of the
covariant curvature rotation and the Laplacian rotation.
The Poisson equation identifies them.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Lift

open MetricConnection

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f u : E3 → ℝ} {p : Flag} {A : ChristoffelField}

def dX (u : E3 → ℝ) (p q : Flag) :=
  Real.exp (-u p.1) • q.2.1 - (fderiv ℝ u p.1 q.1) • X u p

def dY (u : E3 → ℝ) (p q : Flag) :=
  Real.exp (-u p.1) • q.2.2 - (fderiv ℝ u p.1 q.1) • Y u p

def dω₁ (u : E3 → ℝ) (p q : Flag) :=
  fderiv ℝ (fderiv ℝ u) p.1 q.1 (Y u p) + fderiv ℝ u p.1 (dY u p q)

def dω₂ (u : E3 → ℝ) (p q : Flag) :=
  -(fderiv ℝ (fderiv ℝ u) p.1 q.1 (X u p) + fderiv ℝ u p.1 (dX u p q))

def dCarry (A : ChristoffelField) (p q : Flag) (v : E3) (w : ℝ) (a : E3) (b : ℝ) : Flag :=
  (a, w • q.2.2 + b • p.2.2 -
    ((fderiv ℝ A p.1 q.1 v + A p.1 a) p.2.1 + A p.1 v q.2.1),
    (-w) • q.2.1 + (-b) • p.2.1 -
    ((fderiv ℝ A p.1 q.1 v + A p.1 a) p.2.2 + A p.1 v q.2.2))

variable {y : ℝ → Flag} {q : Flag} {t : ℝ}

theorem derivatives (h : HasDerivAt y q t) (hu : ContDiffAt ℝ 2 u (y t).1) :
    HasDerivAt (fun s => X u (y s)) (dX u (y t) q) t ∧
    HasDerivAt (fun s => Y u (y s)) (dY u (y t) q) t ∧
    HasDerivAt (fun s => ω₁ u (y s)) (dω₁ u (y t) q) t ∧
    HasDerivAt (fun s => ω₂ u (y s)) (dω₂ u (y t) q) t := by
  obtain ⟨hx,ha,hb⟩ := components h
  have hr := ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx).neg.exp
  have hd := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  have h₁ : HasDerivAt (fun s => X u (y s)) (dX u (y t) q) t := by
    convert hr.fun_smul ha using 1 <;> try rfl
    simp only [dX,X,Pi.neg_apply,Function.comp_apply]
    module
  have h₂ : HasDerivAt (fun s => Y u (y s)) (dY u (y t) q) t := by
    convert hr.fun_smul hb using 1 <;> try rfl
    simp only [dY,Y,Pi.neg_apply,Function.comp_apply]
    module
  exact ⟨h₁,h₂,hd.clm_apply h₂,(hd.clm_apply h₁).neg⟩

theorem carry_deriv {v : ℝ → E3} {w : ℝ → ℝ} {a : E3} {b : ℝ}
    (h : HasDerivAt y q t) (hA : ContDiffAt ℝ 1 A (y t).1)
    (hv : HasDerivAt v a t) (hw : HasDerivAt w b t) :
    HasDerivAt (fun s => carry A (y s) (v s) (w s))
      (dCarry A (y t) q (v t) (w t) a b) t := by
  obtain ⟨hx,ha,hb⟩ := components h
  have hd := ((hA.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx).clm_apply hv
  have h₁ := (hw.fun_smul hb).fun_sub (hd.clm_apply ha)
  have h₂ := (hw.neg.fun_smul ha).fun_sub (hd.clm_apply hb)
  exact hv.prodMk (h₁.prodMk h₂)

theorem horizontal_derivatives (hA : ContDiffAt ℝ 1 A p.1) (hu : ContDiffAt ℝ 2 u p.1)
    (q : Flag) :
    fderiv ℝ (first A u) p q = dCarry A p q (X u p) (ω₁ u p) (dX u p q) (dω₁ u p q) ∧
    fderiv ℝ (second A u) p q = dCarry A p q (Y u p) (ω₂ u p) (dY u p q) (dω₂ u p q) := by
  let y := fun t : ℝ => p + t • q
  have hz : y 0 = p := by simp [y]
  have hd : HasDerivAt y q 0 := by
    simpa [y] using (((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add p)
  have hm : ContDiffAt ℝ 2 u (y 0).1 := by rwa [hz]
  have hn : ContDiffAt ℝ 1 A (y 0).1 := by rwa [hz]
  obtain ⟨ha,hb,hc,he⟩ := derivatives hd hm
  obtain ⟨hf,hg⟩ := horizontal_smooth (p := y 0) hn hm
  have h₁ := ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hd).unique
    (carry_deriv hd hn ha hc)
  have h₂ := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hd).unique
    (carry_deriv hd hn hb he)
  rw [hz] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem commute_base (C : MetricConnection g) (hf : ContDiffAt ℝ ∞ f p.1) (u : E3 → ℝ) :
    dY u p (first (adjustmentL C f) u p) = dX u p (second (adjustmentL C f) u p) := by
  simp only [dY,dX,first,second,carry,ω₁,ω₂,X,Y,map_smul,smul_apply,smul_eq_mul]
  rw [adjustment_symm C hf p.2.1 p.2.2]
  module

theorem rotate_difference (H : FlatPotential C f S u) (hp : p ∈ flags S g f) :
    dω₂ u p (first (adjustmentL C f) u p) - dω₁ u p (second (adjustmentL C f) u p) =
      -(Real.exp (-u p.1)^2 * metricGauss C f p.1) := by
  rw [← H.trace hp.1 hp.2]
  simp only [dω₂,dω₁,dX,dY,first,second,carry,ω₁,ω₂,X,Y,map_sub,
    map_smul,smul_apply,smul_eq_mul,adjustmentL_apply C f (H.smoothLevel _ hp.1),surfaceHessian]
  ring

theorem carry_commutes (A : ChristoffelField) (p : Flag) (v w a : E3) (r s k l : ℝ)
    (he : commutator A p.1 v w p.2.1 = (l-k) • p.2.2)
    (hd : commutator A p.1 v w p.2.2 = -((l-k) • p.2.1)) :
    dCarry A p (carry A p v r) w s a l = dCarry A p (carry A p w s) v r a k := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply sub_eq_zero.mp
    refine Eq.trans (b := (l-k) • p.2.2 - commutator A p.1 v w p.2.1) ?_ (sub_eq_zero.mpr he.symm)
    simp only [dCarry,carry,commutator,add_apply,map_sub,map_smul]
    module
  · apply sub_eq_zero.mp
    refine Eq.trans (b := -((l-k) • p.2.1) - commutator A p.1 v w p.2.2) ?_ (sub_eq_zero.mpr hd.symm)
    simp only [dCarry,carry,commutator,add_apply,map_sub,map_smul]
    module

theorem bracket (H : FlatPotential C f S u) :
    ZeroBracket (flags S g f) (first (adjustmentL C f) u) (second (adjustmentL C f) u) := by
  intro p hp
  have ha := (adjustmentL_smooth C f (H.smoothLevel _ hp.1)
    (H.positive _ hp.1)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hu := H.smooth _ hp.1
  rw [(horizontal_derivatives (p := p) ha hu _).2,(horizontal_derivatives (p := p) ha hu _).1,
    commute_base C (H.smoothLevel _ hp.1)]
  apply carry_commutes
  · rw [rotate_difference H hp,X,Y,commutator_scale,H.curvature_left hp.1 hp.2,
      smul_neg,smul_smul,neg_smul]
  · rw [rotate_difference H hp,X,Y,commutator_scale,H.curvature_right hp.1 hp.2,
      smul_smul,neg_smul,neg_neg]

abbrev Development (C : MetricConnection g) (f u : E3 → ℝ) (S : Set E3) :=
  Action (flags S g f) (first (adjustmentL C f) u) (second (adjustmentL C f) u)

theorem development (H : FlatPotential C f S u) : Nonempty (Development C f u S) :=
  action (fields H).1 (fields H).2 (bracket H)

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
