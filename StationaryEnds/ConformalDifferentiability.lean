module

public import StationaryEnds.SchoutenControl

/-!
# Differentiability of punctured conformal diffeomorphisms at the vertex

The reciprocal scale estimate bounds the scale itself by applying it to
the inverse. The logarithmic gradient and the Jacobian are then bounded.
Their first derivatives are bounded by the Schouten and connection
equations, so their limits exist and the missing derivatives can be filled.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM
open scoped ContDiff

noncomputable section

def Bounded (f : Coord → ℝ) : Prop := ∃ K > 0, ∀ᶠ x in 𝓝[≠] 0, |f x| ≤ K

namespace Bounded

variable {f g : Coord → ℝ}

theorem of_limit {a : ℝ} (ht : Tendsto f (𝓝[≠] 0) (𝓝 a)) : Bounded f :=
  ⟨|a| + 1, by positivity, (ht.abs.eventually (gt_mem_nhds (lt_add_one _))).mono
    fun _ h => h.le⟩

theorem of_continuous (hf : ContinuousAt f 0) : Bounded f :=
  of_limit (hf.tendsto.mono_left nhdsWithin_le_nhds)

theorem const (a : ℝ) : Bounded (fun _ => a) := of_limit tendsto_const_nhds

theorem cong (hf : Bounded f) (he : f =ᶠ[𝓝[≠] 0] g) : Bounded g := by
  obtain ⟨K, hk, h⟩ := hf
  exact ⟨K, hk, (h.and he).mono fun _ hx => hx.2 ▸ hx.1⟩

theorem add (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x + g x) := by
  obtain ⟨K, hk, h⟩ := hf
  obtain ⟨L, hl, h'⟩ := hg
  exact ⟨K + L, by positivity, (h.and h').mono fun _ hx =>
    (abs_add_le _ _).trans (add_le_add hx.1 hx.2)⟩

theorem sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x - g x) := by
  obtain ⟨K, hk, h⟩ := hf
  obtain ⟨L, hl, h'⟩ := hg
  exact ⟨K + L, by positivity, (h.and h').mono fun _ hx =>
    (abs_sub _ _).trans (add_le_add hx.1 hx.2)⟩

theorem mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x * g x) := by
  obtain ⟨K, hk, h⟩ := hf
  obtain ⟨L, hl, h'⟩ := hg
  refine ⟨K * L, by positivity, ?_⟩
  filter_upwards [h, h'] with x hx hy
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hk.le

theorem uniform {ι : Type} [Finite ι] {v : ι → Coord → ℝ} (hv : ∀ i, Bounded (v i)) :
    ∃ K > 0, ∀ᶠ x in 𝓝[≠] 0, ∀ i, |v i x| ≤ K := by
  choose C _ h using hv
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  refine ⟨max M 1, by positivity, eventually_all.mpr fun i => ?_⟩
  exact (h i).mono fun _ hx => hx.trans (le_max_of_le_left (hM (Set.mem_range_self i)))

theorem sum {v : Fin 3 → Coord → ℝ} (hv : ∀ i, Bounded (v i)) :
    Bounded (fun x => ∑ i, v i x) := by
  obtain ⟨K, hk, h⟩ := uniform hv
  exact ⟨3 * K, by positivity, h.mono fun _ hx => sum_bound hx⟩

theorem limit {f : Coord → ℝ} (hd : ∀ᶠ x in 𝓝[≠] 0, DifferentiableAt ℝ f x)
    (hb : ∀ i, Bounded (pd i f)) : ∃ a, Tendsto f (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨K, hk, h⟩ := uniform hb
  exact limit_of_bounded_partials hk (hd.and h)

end Bounded


variable {q qi q' qi' : Coefficients} {F : Coord → Coord} {c : Coord → ℝ}

namespace Transition

variable (h : Transition q qi q' qi' F c) (hc : Bounded c)
include h hc

theorem jac_bound (a j : Fin 3) : Bounded (fun x => jacMat F x a j) := by
  obtain ⟨K, hk, hb⟩ := hc
  obtain ⟨L, -, hl⟩ := h.uniform
  refine ⟨2 * K + 1, by positivity, ?_⟩
  filter_upwards [hb, hl, h.positive, h.pull] with x hx hh hp he
  have hle := jac_sq_le hh.1.metric hh.2.metric hp
    (show (jacMat F x)ᵀ * q' (F x) * jacMat F x = c x • q x from he) a j
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self (c x), sq_nonneg (jacMat F x a j - 1),
    sq_nonneg (jacMat F x a j + 1)]

theorem phi_bound (i : Fin 3) : Bounded (confPhi c i) := by
  obtain ⟨K, hk, hb⟩ := h.reciprocal
  have hh : Bounded (pd i (fun y => (c y)⁻¹)) := ⟨K, hk, hb.mono fun _ hx => hx.2 i⟩
  refine ((Bounded.const (-1 / 2)).mul (hc.mul hh)).cong ?_
  filter_upwards [h.data] with x hx
  have hp := hx.positive
  rw [pd_reciprocal (hx.scale.differentiableAt (by norm_num)) hp.ne']
  field_simp

theorem scale_pd_bound (i : Fin 3) : Bounded (pd i c) := by
  refine (((Bounded.const 2).mul hc).mul (h.phi_bound hc i)).cong ?_
  filter_upwards [h.positive] with x hx
  exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hx.ne')

omit hc in
theorem comp_bound {f : Coord → ℝ} (hf : ContinuousAt f 0) : Bounded (fun x => f (F x)) :=
  .of_limit (hf.tendsto.comp (h.tends.mono_right nhdsWithin_le_nhds))

theorem raised_bound (k : Fin 3) :
    Bounded (fun x => (qi x *ᵥ fun l => confPhi c l x) k) :=
  Bounded.sum fun l => (Bounded.of_continuous (h.source.smoothInv k l).continuousAt).mul
    (h.phi_bound hc l)

theorem connection_bound (k i j : Fin 3) :
    Bounded (fun x => confB (q x) (qi x) (fun l => confPhi c l x) k i j) := by
  have hh (s t : Fin 3) : Bounded (fun x => if k = s then confPhi c t x else 0) := by
    by_cases he : k = s
    · simpa [he] using h.phi_bound hc t
    · simpa [he] using Bounded.const 0
  exact ((hh i j).add (hh j i)).sub
    ((Bounded.of_continuous (h.source.smooth i j).continuousAt).mul (h.raised_bound hc k))

theorem jac_pd_bound (a j i : Fin 3) : Bounded (pd i (fun x => jacMat F x a j)) := by
  have hb : Bounded (transitionRHS q qi q' qi' F c a j i) :=
    (Bounded.sum fun k => (h.jac_bound hc a k).mul
      ((Bounded.of_continuous (h.source.connection k i j).continuousAt).add
        (h.connection_bound hc k i j))).sub
      (Bounded.sum fun m => Bounded.sum fun p =>
        ((h.comp_bound (h.target.connection a m p).continuousAt).mul
          (h.jac_bound hc m i)).mul (h.jac_bound hc p j))
  refine hb.cong ?_
  filter_upwards [h.data] with x hx
  exact (transition_equation hx.source.metricNear hx.target.metricNear
    (hx.regular.of_le (by norm_num)) (hx.scale.differentiableAt (by norm_num)) hx.positive.ne'
    hx.pull a j i).symm


theorem defect_bound (i j : Fin 3) : Bounded (fun x => defect q qi q' qi' F x i j) :=
  (Bounded.of_continuous (h.source.curvature j i).continuousAt).sub
    (Bounded.sum fun a => Bounded.sum fun b => ((h.jac_bound hc a j).mul
      (h.jac_bound hc b i)).mul (h.comp_bound (h.target.curvature a b).continuousAt))

theorem phi_pd_bound (j i : Fin 3) : Bounded (pd i (confPhi c j)) := by
  have htr : Bounded (fun x => ∑ a, ∑ b, qi x a b * defect q qi q' qi' F x a b) :=
    Bounded.sum fun a => Bounded.sum fun b =>
      (Bounded.of_continuous (h.source.smoothInv a b).continuousAt).mul (h.defect_bound hc a b)
  have hq : Bounded (fun x => quadratic (qi x) fun m => confPhi c m x) :=
    Bounded.sum fun m => (h.phi_bound hc m).mul (h.raised_bound hc m)
  have hΓ : Bounded (fun x => ∑ m, christoffel q qi m i j x * confPhi c m x) :=
    Bounded.sum fun m => (Bounded.of_continuous (h.source.connection m i j).continuousAt).mul
      (h.phi_bound hc m)
  have hij := Bounded.of_continuous (h.source.smooth i j).continuousAt
  refine (((hΓ.add ((h.defect_bound hc i j).sub
    ((htr.mul (Bounded.const (4 : ℝ)⁻¹)).mul hij))).add
    ((h.phi_bound hc i).mul (h.phi_bound hc j))).sub
    ((hq.mul (Bounded.const (2 : ℝ)⁻¹)).mul hij)).cong ?_
  filter_upwards [h.data] with x hx
  rw [scale_equation hx.source hx.target hx.regular hx.scale hx.positive.ne' hx.pull,
    scale_eq hx.source.metricNear, div_eq_mul_inv, div_eq_mul_inv]


omit hc in
theorem continuous : ContinuousAt F 0 := by
  have he : ContinuousAt (Function.update F 0 (F 0)) 0 :=
    continuousAt_update_same.mpr (by rw [h.vertex]; exact h.tends.mono_right nhdsWithin_le_nhds)
  simpa using he

theorem map_c1 : ContDiffAt ℝ 1 F 0 := by
  refine contDiffAt_pi.mpr fun a => ?_
  obtain ⟨K, hk, hb⟩ := Bounded.uniform fun p : Fin 3 × Fin 3 => h.jac_pd_bound hc a p.1 p.2
  refine fill_one hk (continuousAt_pi.mp h.continuous a) ?_
  filter_upwards [h.data, hb] with x hx hv
  refine ⟨(contDiffAt_pi.mp hx.regular a).differentiableAt (by norm_num), fun i => ?_⟩
  exact ⟨(contDiffAt_jacMat hx.regular (m := 2) (by norm_num) a i).differentiableAt (by norm_num),
    fun j => hv (i, j)⟩

theorem scale_extension :
    ∃ a > 0, ContDiffAt ℝ 1 (Function.update c 0 a) 0 := by
  have hd : ∀ᶠ x in 𝓝[≠] 0, DifferentiableAt ℝ c x :=
    h.data.mono fun _ hx => hx.scale.differentiableAt (by norm_num)
  obtain ⟨a, ha⟩ := Bounded.limit hd (h.scale_pd_bound hc)
  obtain ⟨K, hk, hb⟩ := h.reciprocal
  have hp : K⁻¹ ≤ a := by
    refine ge_of_tendsto ha ?_
    filter_upwards [hb, h.positive] with x hx hx0
    exact (inv_le_comm₀ hk hx0).mpr ((le_abs_self _).trans hx.1)
  have hg (i : Fin 3) : ∀ᶠ x in 𝓝[≠] 0, DifferentiableAt ℝ (confPhi c i) x :=
    h.data.mono fun _ hx =>
      (contDiffAt_confPhi hx.scale hx.positive.ne' i).differentiableAt (by norm_num)
  choose b hφ using fun i => Bounded.limit (hg i) (h.phi_pd_bound hc i)
  have hca := fill_zero ha (hd.mono fun _ hx => hx.continuousAt)
  have hcb (i) := fill_zero (hφ i) ((hg i).mono fun _ hx => hx.continuousAt)
  have he : Function.update c 0 a =ᶠ[𝓝[≠] 0] c := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Function.update_of_ne hx _ _
  refine ⟨a, (inv_pos.mpr hk).trans_le hp, ?_⟩
  have h₁ := regularize_partials (n := 0) hca.continuousAt ?_ ?_
    (fun i => (contDiffAt_const (c := (2 : ℝ)) |>.mul hca).mul (hcb i))
  · simpa using h₁
  · filter_upwards [hd, punctured_local_eq he] with x hx he'
    exact hx.congr_of_eventuallyEq he'
  · intro i
    filter_upwards [punctured_local_eq he, h.positive, self_mem_nhdsWithin] with x hx hp hx0
    rw [pd_congr hx, hx.eq_of_nhds, Function.update_of_ne hx0]
    exact (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hp.ne')).symm

theorem smooth :
    ContDiffAt ℝ ∞ F 0 ∧ ∃ a > 0, ContDiffAt ℝ ∞ (Function.update c 0 a) 0 := by
  obtain ⟨a, ha, h₁⟩ := h.scale_extension hc
  have hn : Function.update c 0 a 0 ≠ 0 := by simp [ha.ne']
  have hs := smooth_extension_of_pullback h.source h.target h.vertex hn (h.map_c1 hc) h₁ ?_
  · exact ⟨hs.1, a, ha, hs.2⟩
  · filter_upwards [h.regular, h.pull, self_mem_nhdsWithin] with x hx hp h0
    exact ⟨hx, by rw [hp, confMetric, confMetric, Function.update_of_ne h0]⟩

end Transition

end

end StationaryEnds.Comparison
