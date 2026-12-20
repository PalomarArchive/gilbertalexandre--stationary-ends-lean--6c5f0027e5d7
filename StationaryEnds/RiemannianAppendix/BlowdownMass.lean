module

public import StationaryEnds.RiemannianAppendix.BlowdownSaturation

/-!
# Transport of small boxes in a measured blowdown

At each fixed width one first takes the blowdown limit. Only afterwards
does one send the width to zero. A dilation of the width by a factor
of one plus the width absorbs errors in the pointed convergence.

Both directions of the volume comparison are essential. The forward
bound is the ordinary normal contraction estimate. For the reverse
bound apply the same estimate to the complement of the larger box
and use the volume-ratio limit to control the entire annular window.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

/-- At fixed positive width, send the physical scale to infinity.
Next send the width itself to zero. -/
def mesh := (𝓝[>] (0:ℝ)).curry (atTop : Filter ℕ)

instance : NeBot mesh := by
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _ in mesh, False := by simp [h]
  obtain ⟨d,hd⟩ := (eventually_curry_iff.mp he).exists
  exact hd.exists.choose_spec

def wider (p : ℝ × ℕ) := (p.1 * (1 + p.1),p.2)

lemma mesh_pos : ∀ᶠ p in mesh, 0 < p.1 :=
  eventually_curry_iff.mpr (eventually_mem_nhdsWithin.mono fun _ h => Eventually.of_forall fun _ => h)

lemma mesh_fst : Tendsto Prod.fst mesh (𝓝 (0:ℝ)) :=
  (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds

lemma mesh_snd : Tendsto Prod.snd mesh atTop := tendsto_snd.mono_left curry_le_prod

lemma mesh_wider : Tendsto wider mesh mesh := by
  have hx : Tendsto (fun d : ℝ => d * (1 + d)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh : Continuous (fun d : ℝ => d * (1 + d)) := by fun_prop
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [eventually_mem_nhdsWithin] with d hd
      change 0 < d at hd
      exact mul_pos hd (by positivity)
  intro s hs
  change ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop, (d * (1+d),n) ∈ s
  exact hx.eventually (eventually_curry_iff.mp hs)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : ℕ → ℝ}
  {A B : ℝ × ℕ → Set X} {a b : ℝ}

def mass (μ : Measure X) (S : ℕ → ℝ) (A : ℝ × ℕ → Set X) (p : ℝ × ℕ) :=
  μ.real (A p) / S p.2 ^ 3 / p.1 ^ 3

def Growth (μ : Measure X) (S : ℕ → ℝ) (A : ℝ × ℕ → Set X) (a : ℝ) :=
  Tendsto (mass μ S A) mesh (𝓝 a)

theorem Growth.wide (h : Growth μ S A a) : Growth μ S (A ∘ wider) a := by
  have ht := ((show Tendsto _ _ _ from h).comp mesh_wider).mul
    ((mesh_fst.const_add 1).pow 3)
  rw [add_zero,one_pow,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [mesh_pos] with p hp
  simp only [mass,Function.comp_apply,wider,mul_pow]
  field_simp

variable [MetricSpace X] [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
  {o : X} {r₀ l R v : ℝ}

lemma mesh_excess (hS : Tendsto S atTop atTop)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (r₀ : ℝ) (hl : 0 < l) (hR : 0 < R) :
    Tendsto (fun p => (μ.real (window o r₀ (l * (R * S p.2))) -
      l ^ 3 * μ.real (window o r₀ (R * S p.2))) / S p.2^3 / p.1^3) mesh (𝓝 0) := by
  have he := ((window_limit hvol r₀ (mul_pos hl hR)).sub
    ((window_limit hvol r₀ hR).const_mul (l^3))).comp hS
  rw [show v * (l*R)^3 - l^3 * (v * R^3) = 0 by ring] at he
  refine Tendsto.curry (la := 𝓝[>] (0:ℝ)) (lb := (atTop : Filter ℕ)) (lc := 𝓝 (0:ℝ))
    (f := fun d n => (μ.real (window o r₀ (l * (R * S n))) -
    l ^ 3 * μ.real (window o r₀ (R * S n))) / S n^3 / d^3) ?_
  exact Eventually.of_forall fun d => by
    simpa only [Function.comp_apply,mul_assoc,← mul_div_assoc,← sub_div,zero_div]
      using he.div_const (d^3)

omit [BorelSpace X] in
lemma move_lower (hl : 0 < l) (hl' : l ≤ 1)
    (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀)
    {U V : Set X} {T : ℝ} (hU : U ⊆ window o r₀ T)
    (hV : V ⊆ window o r₀ (l*T)) (hm : MeasurableSet U)
    (h : ∀ x ∈ U \ C.cut, C.f x ∈ V) :
    l ^ 3 * μ.real U ≤ μ.real V := by
  have hs : C.shrink U ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have hm' : μ V ≠ ⊤ := ne_top_of_le_ne_top (window_finite _) (measure_mono hV)
  exact (shrink_lower hl C hU hm (pow_nonneg hl.le 3) fun y hy =>
    (C.ray y ⟨(hU hy.1).2,hy.2⟩).lower hl hl').trans (measureReal_mono hs hm')

lemma move_upper (hl : 0 < l) (hl' : l ≤ 1)
    (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀)
    {U V : Set X} {T : ℝ} (hU : U ⊆ window o r₀ T)
    (hV : V ⊆ window o r₀ (l*T)) (hm : MeasurableSet U)
    (h : ∀ x ∈ (closedBall o r₀)ᶜ \ C.cut, C.f x ∈ V → x ∈ U) :
    μ.real V ≤ l ^ 3 * μ.real U +
      (μ.real (window o r₀ (l*T)) - l ^ 3 * μ.real (window o r₀ T)) := by
  have hf : window o r₀ T \ U ⊆ window o r₀ T := sdiff_subset
  have hd : window o r₀ T \ U ⊆ (closedBall o r₀)ᶜ := fun _ hx => hx.1.2
  have hm' : MeasurableSet (window o r₀ T \ U) := (measurableSet_window T).diff hm
  have hi : Disjoint V (C.shrink (window o r₀ T \ U)) := by
    apply Set.disjoint_left.mpr
    rintro _ hv ⟨x,hx,rfl⟩
    exact hx.1.2 (h x ⟨hd hx.1,hx.2⟩ hv)
  have hs := shrink_subset hl C hf
  have hbound := measureReal_mono (μ := μ) (union_subset hV hs) (window_finite _)
  rw [measureReal_union hi (C.shrink_spec hl hl' hd hm').1
    (ne_top_of_le_ne_top (window_finite _) (measure_mono hV))
    (ne_top_of_le_ne_top (window_finite _) (measure_mono hs))] at hbound
  have hlow := shrink_lower hl C hf hm' (pow_nonneg hl.le 3)
    fun y hy => (C.ray y ⟨hd hy.1,hy.2⟩).lower hl hl'
  rw [measureReal_sdiff hU hm (window_finite _)] at hlow
  linarith

/-- Transport of densities requires only inclusions with a vanishing
relative enlargement. No derivative of the physical normal map
is compared to a derivative in the limit. -/
theorem mass_transport (hS : Tendsto S atTop atTop)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 < R)
    (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀)
    (ha : Growth μ S A a) (hb : Growth μ S B b)
    (hA : ∀ᶠ p in mesh, MeasurableSet (A p) ∧ A p ⊆ window o r₀ (R * S p.2))
    (hB : ∀ᶠ p in mesh, B p ⊆ window o r₀ (l * (R * S p.2)))
    (hf : ∀ᶠ p in mesh, ∀ x ∈ A p \ C.cut, C.f x ∈ B (wider p))
    (hb' : ∀ᶠ p in mesh, ∀ x ∈ (closedBall o r₀)ᶜ \ C.cut, C.f x ∈ B p → x ∈ A (wider p)) :
    b = l ^ 3 * a := by
  have hs := (hS.comp mesh_snd).eventually (eventually_gt_atTop 0)
  have hlim := mesh_excess hS hvol r₀ hl hR
  have h₁ := Tendsto.const_mul (l^3) (show Tendsto _ _ _ from ha)
  have h₂ := (Tendsto.const_mul (l^3) (show Tendsto _ _ _ from ha.wide)).add hlim
  rw [add_zero] at h₂
  refine le_antisymm (le_of_tendsto_of_tendsto hb h₂ ?_)
    (le_of_tendsto_of_tendsto h₁ hb.wide ?_)
  · filter_upwards [mesh_wider.eventually hA,hB,hb',mesh_pos,hs] with p hp hq hr hd hu
    have h := move_upper hl hl' C hp.2 hq hp.1 hr
    have h' := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h
      (pow_nonneg (le_of_lt hu) 3)) (pow_nonneg hd.le 3)
    rw [add_div,add_div,mul_div_assoc,mul_div_assoc] at h'
    exact h'
  · filter_upwards [hA,mesh_wider.eventually hB,hf,mesh_pos,hs] with p hp hq hr hd hu
    have h := move_lower hl hl' C hp.2 hq hp.1 hr
    have h' := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h
      (pow_nonneg (le_of_lt hu) 3)) (pow_nonneg hd.le 3)
    rw [mul_div_assoc,mul_div_assoc] at h'
    exact h'

end StationaryEnds.RiemannianAppendix.Blowdown
