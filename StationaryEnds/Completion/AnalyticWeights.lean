module

public import StationaryEnds.Completion.PuncturedCompletion
public import StationaryEnds.UnrestrictedUniqueness

/-!
# Weighted derivatives of analytic punctured germs

A punctured decay estimate for a function with an analytic representative
gives the corresponding Cartesian decay at every derivative order.
Transfer the order across the equivalence between the Euclidean norm
and the coordinate supremum norm before using vanishing Taylor jets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.Completion.Coupled.Punctured
open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal ContDiff

open Asymptotics

variable {f g : Scalar} {n : ℕ} {p : ℝ}

lemma order_comp {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
    {u : F → V} (h : u =O[𝓝 (0:F)] (fun x => ‖x‖ ^ n)) (L : E →L[ℝ] F) :
    (u ∘ L) =O[𝓝 (0:E)] (fun x => ‖x‖ ^ n) := by
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  exact (h.comp_tendsto ht).trans ((L.isBigO_comp id (𝓝 0)).norm_left.norm_right.pow n)

lemma decay_of_order (h : f =O[𝓝 0] (fun x => ‖x‖ ^ n)) : Decay n f := by
  obtain ⟨c,hc,he⟩ := h.exists_pos
  refine ⟨c,hc.le,?_⟩
  filter_upwards [he.bound.filter_mono nhdsWithin_le_nhds] with x hx
  rw [norm_pow,norm_norm,Real.norm_eq_abs] at hx
  rwa [Real.rpow_natCast]

lemma Decay.order (h : Decay n f) (hf : ContinuousAt f 0) : f =O[𝓝 0] (fun x => ‖x‖ ^ n) := by
  have h₀ : n ≠ 0 → f 0 = 0 := fun hn => tendsto_nhds_unique
    (hf.tendsto.mono_left nhdsWithin_le_nhds) (h.tendsto_zero (by positivity))
  obtain ⟨C,hC,he⟩ := h
  refine IsBigO.of_bound (C+‖f 0‖) ?_
  filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
  simp only [norm_pow,norm_norm]
  by_cases hp : x = 0
  · subst x
    by_cases hn : n = 0
    · simpa only [hn,pow_zero,mul_one] using le_add_of_nonneg_left (a := ‖f 0‖) hC
    rw [h₀ hn,norm_zero]
    positivity
  have h' := hx hp
  rw [Real.rpow_natCast] at h'
  rw [Real.norm_eq_abs]
  exact h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _))
    (by positivity))

lemma Decay.dd_of_analytic (h : Decay (↑(n+1:ℕ)) f) (ha : AnalyticAt ℝ f 0)
    (i : Fin 3) : Decay n (dd i f) := by
  let L : R3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)
  have hh : AnalyticAt ℝ (f ∘ L.symm) 0 := ha.comp_of_eq (L.symm.analyticAt 0) (map_zero _)
  have hd := Unrestricted.isO_fderiv hh (order_comp (h.order ha.continuousAt)
    L.symm.toContinuousLinearMap)
  have ht := (ContinuousLinearMap.apply ℝ ℝ (L (ev i))).isBigO_comp (fderiv ℝ (f ∘ L.symm))
    (𝓝 0)
  have hx := order_comp (ht.trans hd) L.toContinuousLinearMap
  refine decay_of_order (hx.congr' ?_ EventuallyEq.rfl)
  filter_upwards [ha.eventually_analyticAt] with x hxa
  change fderiv ℝ (f ∘ L.symm) (L x) (L (ev i)) = fderiv ℝ f x (ev i)
  rw [fderiv_comp _ (by rw [L.symm_apply_apply]; exact hxa.differentiableAt)
    L.symm.differentiableAt,L.symm.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,L.symm_apply_apply,L.symm_apply_apply]

lemma analytic_dd {x : R3} (ha : AnalyticAt ℝ f x) (i : Fin 3) : AnalyticAt ℝ (dd i f) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (ev i)).analyticAt _).comp ha.fderiv

lemma analytic_ddl {x : R3} (ha : AnalyticAt ℝ f x) (l : List (Fin 3)) : AnalyticAt ℝ (ddl l f) x := by
  induction l with
  | nil => exact ha
  | cons i _ ih => exact analytic_dd ih i

lemma decay_zero (hf : ContinuousAt f 0) : Decay 0 f := by
  refine Decay.bounded (show 0 ≤ |f 0|+1 by positivity) ?_
  filter_upwards [(hf.abs.tendsto.eventually
    (gt_mem_nhds (show |f 0| < |f 0| + 1 by linarith))).filter_mono
      nhdsWithin_le_nhds] with x hx
  exact hx.le

/-- Every Cartesian derivative costs at most one power of the radius. -/
def AllDecay (p : ℝ) (f : Scalar) : Prop :=
  ∀ l : List (Fin 3), Decay (p - l.length) (ddl l f)

lemma AllDecay.congr (h : AllDecay p f) (he : g =ᶠ[𝓝[≠] 0] f) : AllDecay p g := by
  obtain ⟨r,hr,hg⟩ := punct_of_eventually he
  exact fun l => (h l).on_punct hr (ddl_eqOn (isOpen_punct r) hg l)

lemma Decay.all_of_analytic (h : Decay n f) (ha : AnalyticAt ℝ f 0) : AllDecay n f := by
  intro l
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    by_cases hl : l.length < n
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show l.length+1 ≤ n from hl)
      rw [hk,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one,
        add_sub_cancel_left]
      rw [hk,Nat.cast_add,Nat.cast_add,Nat.cast_one,
        show (l.length:ℝ) + 1 + k - l.length = ↑(k+1:ℕ) by push_cast; ring] at ih
      exact ih.dd_of_analytic (analytic_ddl ha l) i
    refine (decay_zero (analytic_ddl ha _).continuousAt).weaken ?_
    rw [sub_nonpos]
    exact_mod_cast (show n ≤ (i::l).length by simp; omega)

lemma Decay.all_of_extension (h : Decay n f) (ha : AnalyticAt ℝ g 0)
    (he : f =ᶠ[𝓝[≠] 0] g) : AllDecay n f :=
  ((h.congr he.symm).all_of_analytic ha).congr he

end StationaryEnds.Completion.Coupled.Punctured
