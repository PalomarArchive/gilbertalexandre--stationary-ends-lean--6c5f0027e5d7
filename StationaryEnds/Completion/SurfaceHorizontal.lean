module

public import StationaryEnds.Completion.SurfaceCurvaturePair
public import StationaryEnds.Completion.SurfaceAction

/-!
# The two horizontal vector fields

After conformal scaling each orthonormal pair gives two base directions.
The covariant rotation of the pair is the corresponding directional
derivative of the conformal potential in the perpendicular direction.
Three scalar first integrals prove invariance of the compact flag bundle.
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

def carry (A : ChristoffelField) (p : Flag) (v : E3) (w : ℝ) : Flag :=
  (v, w • p.2.2 - A p.1 v p.2.1, (-w) • p.2.1 - A p.1 v p.2.2)

def X (u : E3 → ℝ) (p : Flag) := Real.exp (-u p.1) • p.2.1
def Y (u : E3 → ℝ) (p : Flag) := Real.exp (-u p.1) • p.2.2
def ω₁ (u : E3 → ℝ) (p : Flag) := fderiv ℝ u p.1 (Y u p)
def ω₂ (u : E3 → ℝ) (p : Flag) := -fderiv ℝ u p.1 (X u p)

def first (A : ChristoffelField) (u : E3 → ℝ) (p : Flag) :=
  carry A p (X u p) (ω₁ u p)

def second (A : ChristoffelField) (u : E3 → ℝ) (p : Flag) :=
  carry A p (Y u p) (ω₂ u p)

theorem carry_columns (A : ChristoffelField) (p : Flag) (a b : E3) (r s : ℝ) (z : ℝ × ℝ) :
    columns (carry A p a r) (carry A p b s) z =
      carry A p (columns a b z) (z.1 * r + z.2 * s) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [columns_apply,carry,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      map_add,map_smul,add_apply,smul_apply] <;> module

theorem carry_smooth {v : Flag → E3} {w : Flag → ℝ} (hA : ContDiffAt ℝ 1 A p.1)
    (hv : ContDiffAt ℝ 1 v p) (hw : ContDiffAt ℝ 1 w p) :
    ContDiffAt ℝ 1 (fun q => carry A q (v q) (w q)) p := by
  have hm := (hA.comp p contDiffAt_fst).clm_apply hv
  have ha : ContDiffAt ℝ 1 (fun q : Flag => q.2.1) p := contDiffAt_snd.fst
  have hb : ContDiffAt ℝ 1 (fun q : Flag => q.2.2) p := contDiffAt_snd.snd
  exact hv.prodMk (((hw.smul hb).sub (hm.clm_apply ha)).prodMk
    ((hw.neg.smul ha).sub (hm.clm_apply hb)))

theorem horizontal_smooth (hA : ContDiffAt ℝ 1 A p.1) (hu : ContDiffAt ℝ 2 u p.1) :
    ContDiffAt ℝ 1 (first A u) p ∧ ContDiffAt ℝ 1 (second A u) p := by
  have hr := ((hu.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).comp p contDiffAt_fst).neg.exp
  have hx : ContDiffAt ℝ 1 (X u) p := hr.smul contDiffAt_snd.fst
  have hy : ContDiffAt ℝ 1 (Y u) p := hr.smul contDiffAt_snd.snd
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).comp p contDiffAt_fst
  exact ⟨carry_smooth hA hx (hd.clm_apply hy),carry_smooth hA hy (hd.clm_apply hx).neg⟩

theorem constant {r : ℝ → ℝ} {t : ℝ} (h : ∀ᶠ s in 𝓝 t, HasDerivAt r 0 s) :
    ∀ᶠ s in 𝓝 t, r s = r t := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  have hd (s) (hs : s ∈ ball t ε) : HasDerivAt r 0 s := hb hs
  filter_upwards [ball_mem_nhds t hε] with s hs
  apply (convex_ball t ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) _ hs (mem_ball_self hε)
  intro z hz
  rw [fderivWithin_of_isOpen isOpen_ball hz,(hd z hz).hasFDerivAt.fderiv]
  ext
  simp

theorem components {y : ℝ → Flag} {t : ℝ} {q : Flag} (h : HasDerivAt y q t) :
    HasDerivAt (fun s => (y s).1) q.1 t ∧
    HasDerivAt (fun s => (y s).2.1) q.2.1 t ∧ HasDerivAt (fun s => (y s).2.2) q.2.2 t := by
  have hq := (ContinuousLinearMap.snd ℝ E3 Basis2).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ E3 Basis2).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t hq,
    (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t hq⟩

def defect (f : E3 → ℝ) (p : Flag) :=
  (fderiv ℝ f p.1 p.2.1)^2 + (fderiv ℝ f p.1 p.2.2)^2

theorem squares {a b : ℝ} : a^2 + b^2 = 0 ↔ a = 0 ∧ b = 0 := by
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)]
  simp

theorem defect_tangent {f : E3 → ℝ} {p : Flag} : defect f p = 0 ↔
    fderiv ℝ f p.1 p.2.1 = 0 ∧ fderiv ℝ f p.1 p.2.2 = 0 := by
  simp [defect,squares]

theorem defect_deriv {y : ℝ → Flag} {t : ℝ} {v : E3} {w : ℝ}
    (h : HasDerivAt y (carry (adjustmentL C f) (y t) v w) t)
    (hf : ContDiffAt ℝ 2 f (y t).1) (hp : 0 < C.gradientSq f (y t).1) :
    HasDerivAt (fun s => defect f (y s)) 0 t := by
  obtain ⟨hx,ha,hb⟩ := components h
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  have he := ((hd.clm_apply ha).pow 2).add ((hd.clm_apply hb).pow 2)
  simp only [carry,Function.comp_apply,map_sub,map_smul,smul_eq_mul,adjustment_normal C hp] at he
  convert he using 1 <;> first | rfl | ring

def gramDefect (g : E3 → Bil3) (p : Flag) :=
  (g p.1 p.2.1 p.2.1 - 1)^2 + (g p.1 p.2.2 p.2.2 - 1)^2 + 2 * (g p.1 p.2.1 p.2.2)^2

theorem gramDefect_ortho (C : MetricConnection g) : gramDefect g p = 0 ↔
    Ortho (g p.1) p.2 := by
  unfold gramDefect
  constructor
  · intro he
    have hz : g p.1 p.2.1 p.2.2 = 0 := by
      nlinarith [sq_nonneg (g p.1 p.2.1 p.2.1 - 1),sq_nonneg (g p.1 p.2.2 p.2.2 - 1)]
    rw [hz] at he
    have h₀ : (g p.1 p.2.1 p.2.1 - 1)^2 + (g p.1 p.2.2 p.2.2 - 1)^2 = 0 := by simpa using he
    obtain ⟨ha,hb⟩ := squares.mp h₀
    exact ⟨sub_eq_zero.mp ha,hz,(C.symm _ _ _).trans hz,sub_eq_zero.mp hb⟩
  · intro h
    simp [h.aa,h.bb,h.ab]

theorem gramDefect_deriv {y : ℝ → Flag} {t : ℝ} {v : E3} {w : ℝ}
    (h : HasDerivAt y (carry (adjustmentL C f) (y t) v w) t)
    (ht : defect f (y t) = 0) :
    HasDerivAt (fun s => gramDefect g (y s)) 0 t := by
  obtain ⟨hx,ha,hb⟩ := components h
  obtain ⟨he,hj⟩ := defect_tangent.mp ht
  have h₁ := ((C.product_rule hx ha ha).sub_const 1).pow 2
  have h₂ := ((C.product_rule hx hb hb).sub_const 1).pow 2
  have h₃ := ((C.product_rule hx ha hb).pow 2).const_mul 2
  have hn (z : E3) : g (y t).1 z (C.normalized f (y t).1) =
      g (y t).1 (C.normalized f (y t).1) z := C.symm _ _ _
  have hd := (h₁.add h₂).add h₃
  simp only [carry,adjustment_formula,map_sub,map_add,map_smul,add_apply,sub_apply,smul_apply,
    smul_eq_mul,hn,C.normalized_perp he,C.normalized_perp hj,
    C.symm (y t).1 (y t).2.2 (y t).2.1] at hd
  convert hd using 1 <;> first | rfl | ring

theorem carries (M : MetricLevel C f S) {v : Flag → E3} {w : Flag → ℝ}
    (hv : ∀ q, defect f q = 0 → fderiv ℝ f q.1 (v q) = 0) :
    Stable (flags S g f) (fun q => carry (adjustmentL C f) q (v q) (w q)) := by
  intro y t ht hd
  have hc : ContinuousAt (fun s => (y s).1) t :=
    (components hd.self_of_nhds).1.continuousAt
  have hf := M.smoothLevel _ ht.1
  have hs : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 f (y s).1 :=
    hc.eventually ((hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  have hp : ∀ᶠ s in 𝓝 t, 0 < C.gradientSq f (y s).1 :=
    hc.eventually ((C.gradientSq_smooth hf).continuousAt.eventually (lt_mem_nhds (M.positive _ ht.1)))
  have he : ∀ᶠ s in 𝓝 t, defect f (y s) = 0 := by
    have hz := defect_tangent.mpr ⟨ht.2.left,ht.2.right⟩
    rw [← hz]
    exact constant (r := fun s => defect f (y s))
      ((hd.and (hs.and hp)).mono fun s h => defect_deriv h.1 h.2.1 h.2.2)
  have hk : ∀ᶠ s in 𝓝 t, gramDefect g (y s) = 0 := by
    have hz := (gramDefect_ortho (p := y t) C).mpr ht.2.toOrtho
    rw [← hz]
    exact constant (r := fun s => gramDefect g (y s))
      ((hd.and he).mono fun s h => gramDefect_deriv h.1 h.2)
  have hl : ∀ᶠ s in 𝓝 t, f (y s).1 = f (y t).1 := by
    apply constant (r := fun s => f (y s).1)
    filter_upwards [hd,he,hs] with s h h₀ h₁
    rw [← hv _ h₀]
    exact (h₁.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (components h).1
  obtain ⟨b,hb⟩ := M.levelEq
  have hbt := hb _ ht.1
  filter_upwards [hc.eventually hbt,he,hk,hl] with s h₀ h₁ h₂ h₃
  exact ⟨h₀.mpr (h₃.trans (hbt.self_of_nhds.mp ht.1)), (gramDefect_ortho C).mp h₂,
    (defect_tangent.mp h₁).1,(defect_tangent.mp h₁).2⟩

theorem fields (H : FlatPotential C f S u) :
    Field (flags S g f) (first (adjustmentL C f) u) ∧
    Field (flags S g f) (second (adjustmentL C f) u) := by
  have hs (q) (hq : q ∈ flags S g f) :=
    horizontal_smooth (p := q) ((adjustmentL_smooth C f (H.smoothLevel _ hq.1)
      (H.positive _ hq.1)).of_le (by simp)) (H.smooth _ hq.1)
  refine ⟨⟨H.compact_flags,fun q hq => (hs q hq).1,
    carries H.toMetricLevel (v := X u) (w := ω₁ u) ?_⟩,
    ⟨H.compact_flags,fun q hq => (hs q hq).2,
    carries H.toMetricLevel (v := Y u) (w := ω₂ u) ?_⟩⟩
  · intro q h
    rw [X,map_smul,(defect_tangent.mp h).1,smul_zero]
  · intro q h
    rw [Y,map_smul,(defect_tangent.mp h).2,smul_zero]

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
