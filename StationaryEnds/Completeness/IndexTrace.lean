module

public import StationaryEnds.Completeness.ParallelTransport
public import StationaryEnds.Completeness.TripleVariation

/-!
# The transverse trace on an arbitrary minimizing arc

A scalar test times either parallel normal field has covariant
derivative equal to the ordinary derivative times that same field.
Tracing their two index forms recovers precisely the Ricci term.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}

variable {W : ℝ → Frame} {f v L : ℝ → ℝ}

def variation (W : ℝ → Frame) (i : Fin 3) (f : ℝ → ℝ) (t : ℝ) :=
  f t • W t (axes i)

def fieldDerivative (C : MetricConnection g) (q u : ℝ → E3) (W : ℝ → Frame)
    (i : Fin 3) (f v : ℝ → ℝ) (t : ℝ) :=
  v t • W t (axes i) - C.Γ (q t) (u t) (variation W i f t)

lemma Along.subarc (h : Along C q u a b W) (hs : a ≤ s) (ht : t ≤ b) :
    Along C q u s t W := by
  have hi : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  exact ⟨fun i x hx => h.column i x (hi hx), fun x hx => h.ortho x (hi hx),
    fun x hx => h.axis x (hi hx)⟩

lemma Along.admissible (hw : Along C q u a b W) (hu : C.UnitArc a b q u)
    (hf : IndexForm.Admissible a b f v) (i : Fin 3) :
    IndexForm.Admissible a b (variation W i f) (fieldDerivative C q u W i f v) := by
  constructor
  · intro t ht
    refine ((hf.1 t ht).smul (hw.column i t ht)).congr_deriv ?_
    simp only [fieldDerivative,variation,sub_eq_add_neg,map_smul,smul_neg]
    exact add_comm _ _
  have hq : ContinuousOn q (Icc a b) := fun t ht =>
    (hu.tangent t ht).continuousAt.continuousWithinAt
  have hw' : ContinuousOn (fun x => W x (axes i)) (Icc a b) := fun t ht =>
    (hw.column i t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hf.1 t ht).continuousAt.continuousWithinAt
  exact (hf.2.smul hw').sub (((C.smoothΓ.continuous.comp_continuousOn hq).clm_apply
    hu.admissible.2).clm_apply (hc.smul hw'))

lemma tidal_smul (C : MetricConnection g) (x y z : E3) (c : ℝ) :
    C.curvature x (c • z) y y = c • C.curvature x z y y :=
  (C.tidalMap x y).map_smul c z

lemma Along.density (hw : Along C q u a b W) {x : ℝ} (hx : x ∈ Icc a b)
    (i : Fin 3) (f v : ℝ → ℝ) :
    C.indexDensity (q x) (u x) (variation W i f x) (fieldDerivative C q u W i f v x) =
      v x ^ 2 - f x ^ 2 * g (q x)
        (C.curvature (q x) (W x (axes i)) (u x) (u x)) (W x (axes i)) := by
  rw [indexDensity,fieldDerivative,sub_add_cancel,variation,tidal_smul]
  simp only [map_smul,smul_apply,smul_eq_mul,frame_pairing (hw.ortho x hx),axes_inner,
    ite_true]
  ring

def normalIndex (C : MetricConnection g) (q u : ℝ → E3) (W : ℝ → Frame)
    (i : Fin 3) (a b : ℝ) (f v : ℝ → ℝ) :=
  action C.indexDensity a b q u (variation W i f) (fieldDerivative C q u W i f v) 0

def cost (L : ℝ → ℝ) (a b : ℝ) (f v : ℝ → ℝ) :=
  ∫ x in a..b, v x ^ 2 - f x ^ 2 * L x ^ 2

lemma Along.trace (hw : Along C q u a b W) (hu : C.UnitArc a b q u)
    (hab : a ≤ b) (hc : ContinuousOn L (Icc a b))
    (hr : ∀ x ∈ Icc a b, 2 * L x ^ 2 ≤ C.ricci (q x) (u x))
    (hf : IndexForm.Admissible a b f v) :
    normalIndex C q u W 1 a b f v + normalIndex C q u W 2 a b f v ≤
      2 * cost L a b f v := by
  have hh (i : Fin 3) := C.index_regular.integrable hab hu.admissible (hw.admissible hu hf i)
  have hc' : ContinuousOn f (Icc a b) := fun t ht => (hf.1 t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun x => v x ^ 2 - f x ^ 2 * L x ^ 2) volume a b :=
    ((hf.2.pow 2).sub ((hc'.pow 2).mul (hc.pow 2))).intervalIntegrable_of_Icc hab
  rw [normalIndex,normalIndex,action_zero,action_zero,← intervalIntegral.integral_add
    (hh 1) (hh 2),cost,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ((hh 1).add (hh 2)) (hi.const_mul _) fun x hx => ?_
  rw [hw.density hx,hw.density hx]
  have he := hr x hx
  rw [C.ricci_frame _ _ (hw.ortho x hx),Fin.sum_univ_three,hw.axis x hx,
    C.curvature_same,map_zero,zero_apply,zero_add] at he
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (f x))]

theorem traced_index {f₁ v₁ f₂ v₂ f₃ v₃ : ℝ → ℝ}
    (h : Physical μ Φ g) (hmin : dist (Φ (q b)) (Φ (q a)) = b-a)
    (hu : C.UnitArc a b q u) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hc : ContinuousOn L (Icc a b))
    (hr : ∀ x ∈ Icc a b, 2 * L x ^ 2 ≤ C.ricci (q x) (u x))
    (h₁ : IndexForm.Admissible a s f₁ v₁) (h₂ : IndexForm.Admissible s t f₂ v₂)
    (h₃ : IndexForm.Admissible t b f₃ v₃)
    (ha : f₁ a = 0) (hs : f₁ s = f₂ s) (ht : f₂ t = f₃ t) (hb : f₃ b = 0) :
    0 ≤ cost L a s f₁ v₁ + cost L s t f₂ v₂ + cost L t b f₃ v₃ := by
  obtain ⟨W,hW⟩ := parallel_exists hu (has.trans (hst.trans htb))
  have j₁ := unit_subarc hu le_rfl (hst.trans htb)
  have j₂ := unit_subarc hu has htb
  have j₃ := unit_subarc hu (has.trans hst) le_rfl
  have w₁ := hW.subarc le_rfl (hst.trans htb)
  have w₂ := hW.subarc has htb
  have w₃ := hW.subarc (has.trans hst) le_rfl
  have hn (i : Fin 3) : 0 ≤ normalIndex C q u W i a s f₁ v₁ +
      normalIndex C q u W i s t f₂ v₂ + normalIndex C q u W i t b f₃ v₃ :=
    three_index h hmin hu has hst htb
      (w₁.admissible j₁ h₁ i) (w₂.admissible j₂ h₂ i) (w₃.admissible j₃ h₃ i)
      (by simp [variation,ha]) (by simp [variation,hs])
      (by simp [variation,ht]) (by simp [variation,hb])
  have i₁ : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl (hst.trans htb)
  have i₂ : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have i₃ : Icc t b ⊆ Icc a b := Icc_subset_Icc (has.trans hst) le_rfl
  have hl := w₁.trace j₁ has (hc.mono i₁) (fun x hx => hr x (i₁ hx)) h₁
  have hm := w₂.trace j₂ hst (hc.mono i₂) (fun x hx => hr x (i₂ hx)) h₂
  have hp := w₃.trace j₃ htb (hc.mono i₃) (fun x hx => hr x (i₃ hx)) h₃
  linarith only [hn 1,hn 2,hl,hm,hp]

end StationaryEnds.Completeness
