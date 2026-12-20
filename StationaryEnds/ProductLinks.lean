module

public import StationaryEnds.TwistPullback

/-!
# Isometries of full product tails

An isometry and its inverse are germs on entire product neighborhoods.
The two ends of the map may be in different coordinates. This permits
composition with inversion and the analytic normalizing maps.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

open SectionChange Marked

def puncture : Filter Point := 𝓝[≠] (0 : Point)
def beyond : Filter Point := comap eucR atTop
def innerEnd : Filter Event := comap spat puncture

def Stable {E : Type} [TopologicalSpace E] (l : Filter E) : Prop :=
  ∀ ⦃P : E → Prop⦄, (∀ᶠ x in l, P x) → ∀ᶠ x in l, ∀ᶠ y in 𝓝 x, P y

theorem puncture_stable : Stable puncture := by
  intro P h
  filter_upwards [self_mem_nhdsWithin, (eventually_nhdsWithin_iff.mp h).eventually_nhds
    |>.filter_mono nhdsWithin_le_nhds] with x hx he
  filter_upwards [he, isOpen_compl_singleton.eventually_mem hx] with y h1 h2
  exact h1 h2

theorem inner_stable : Stable innerEnd := by
  intro P h
  rw [innerEnd, eventually_comap] at h ⊢
  filter_upwards [puncture_stable h] with x hx
  rintro p rfl
  exact (spatL.continuous.continuousAt.tendsto.eventually hx).mono fun y hy => hy y rfl

theorem outer_eq : atEnd = comap spat beyond := by
  rw [atEnd, ADM.infinity, beyond, comap_comap, comap_comap]
  congr 1
  funext p
  exact space_norm p

theorem outer_stable : Stable atEnd := fun _ h => local_tail h

theorem slice_tendsto (l : Filter Point) : Tendsto slice l (comap spat l) := by
  rw [tendsto_comap_iff]
  simp only [Function.comp_def, spat_slice]
  exact tendsto_id

structure Link (l m : Filter Event) (g h : Spacetime) (Φ Ψ : Transform) : Prop where
  sends : Tendsto Φ l m
  returns : Tendsto Ψ m l
  left : Ψ ∘ Φ =ᶠ[l] id
  right : Φ ∘ Ψ =ᶠ[m] id
  smooth : ∀ᶠ p in l, ContDiffAt ℝ ∞ Φ p
  inv : ∀ᶠ p in m, ContDiffAt ℝ ∞ Ψ p
  time : ∀ᶠ p in l, fderiv ℝ Φ p vector = vector
  metric : ∀ᶠ p in l, pullMetric Φ h p = g p

variable {l m n : Filter Event} {g h k : Spacetime} {Φ Ψ Υ Χ : Transform}

theorem compose_metric {d : ℕ} {A B : (Fin d → ℝ) → Fin d → ℝ}
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A (B x)) (hB : DifferentiableAt ℝ B x) :
    pullMetric (A ∘ B) g x = pullMetric B (pullMetric A g) x := by
  have hJ : jacMat (A ∘ B) x = jacMat A (B x) * jacMat B x := by
    ext i j
    change pd j (fun z => A (B z) i) x = _
    rw [pd_comp (f := fun y => A y i) (differentiableAt_pi.mp hA i) hB, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [pullMetric, hJ, Matrix.transpose_mul, Matrix.mul_assoc, Function.comp_apply]

theorem pull_id {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    pullMetric id g x = g x := by
  have he : jacMat id x = 1 := by
    ext i j
    rw [jacMat_apply_eq differentiableAt_id, fderiv_id]
    simp [Matrix.one_apply, Pi.single_apply]
  simp [pullMetric, he]

namespace Link

theorem diff (T : Link l m g h Φ Ψ) : ∀ᶠ p in l, DifferentiableAt ℝ Φ p :=
  T.smooth.mono fun _ h => h.differentiableAt (by simp)

theorem diff_inv (T : Link l m g h Φ Ψ) : ∀ᶠ p in m, DifferentiableAt ℝ Ψ p :=
  T.inv.mono fun _ h => h.differentiableAt (by simp)

theorem compose (T : Link l m g h Φ Ψ) (U : Link m n h k Υ Χ) :
    Link l n g k (Υ ∘ Φ) (Ψ ∘ Χ) := by
  refine ⟨U.sends.comp T.sends, T.returns.comp U.returns, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [T.left, T.sends.eventually U.left] with p hp hq
    exact (congrArg Ψ hq).trans hp
  · filter_upwards [U.right, U.returns.eventually T.right] with p hp hq
    exact (congrArg Υ hq).trans hp
  · filter_upwards [T.smooth, T.sends.eventually U.smooth] with p hp hq
    exact hq.comp p hp
  · filter_upwards [U.inv, U.returns.eventually T.inv] with p hp hq
    exact hq.comp p hp
  · filter_upwards [T.diff, T.sends.eventually U.diff, T.time, T.sends.eventually U.time]
      with p hf hu hc hd
    rw [fderiv_comp p hu hf, ContinuousLinearMap.comp_apply, hc, hd]
  · filter_upwards [T.diff, T.sends.eventually U.diff, T.metric, T.sends.eventually U.metric]
      with p hf hu hc hd
    rw [compose_metric k hu hf, ← hc, pullMetric, hd]
    rfl

theorem reverse (T : Link l m g h Φ Ψ) (hl : Stable l) (hm : Stable m) :
    Link m l h g Ψ Φ := by
  refine ⟨T.returns, T.sends, T.right, T.left, T.inv, T.smooth, ?_, ?_⟩
  · filter_upwards [T.returns.eventually (hl T.left), T.right,
      T.returns.eventually T.diff, T.diff_inv, T.returns.eventually T.time] with p h1 h2 hd hi ht
    change Φ (Ψ p) = p at h2
    have h' : Ψ ∘ Φ =ᶠ[𝓝 (Ψ p)] id := h1
    have he := congrArg (fun f : Event →L[ℝ] Event => f vector) (h'.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_comp _ (by rwa [h2]) hd, fderiv_id, ContinuousLinearMap.comp_apply, ht, h2] at he
    exact he
  · filter_upwards [hm T.right, T.returns.eventually T.diff, T.diff_inv,
      T.returns.eventually T.metric] with p h1 hd hi ht
    have he : Φ ∘ Ψ =ᶠ[𝓝 p] id := h1
    rw [← pull_id h p, ← pull_congr he (hd.comp p hi) h, compose_metric h hd hi]
    rw [pullMetric, ← ht]
    rfl

theorem radial {A B : Representative} (T : Link atEnd atEnd A.metric B.metric Φ Ψ) :
    ProductIsometry A B Φ Ψ :=
  ⟨T.sends, T.returns, T.left, T.right, T.smooth, T.inv, T.time, T.metric⟩

theorem of_radial {A B : Representative} (T : ProductIsometry A B Φ Ψ) :
    Link atEnd atEnd A.metric B.metric Φ Ψ :=
  ⟨T.sends, T.returns, T.left, T.right, T.smooth, T.inverse_smooth, T.time, T.metric⟩

end Link

def rise (F : Maps) (p : Event) : Event := Fin.cons (p 0) (F (spat p))

theorem spat_rise (F : Maps) (p : Event) : spat (rise F p) = F (spat p) := by
  ext i
  simp [spat, rise]

theorem zero_rise (F : Maps) (p : Event) : rise F p 0 = p 0 := by simp [rise]

variable {F L : Maps} {p : Event}

theorem rise_smooth {r : WithTop ℕ∞} (h : ContDiffAt ℝ r F (spat p)) :
    ContDiffAt ℝ r (rise F) p := by
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [zero_rise]
    fun_prop
  | succ i =>
    simp only [rise, Fin.cons_succ]
    exact contDiffAt_spat (contDiffAt_pi.mp h i)

theorem rise_jac (h : DifferentiableAt ℝ F (spat p)) :
    jacMat (rise F) p = affA 1 0 (jacMat F (spat p)) := by
  ext i j
  change pd j (fun q => rise F q i) p = _
  cases i using Fin.cases with
  | zero =>
    simp only [zero_rise, pd_coord]
    fin_cases j <;> simp [affA]
  | succ i =>
    simp only [rise, Fin.cons_succ]
    cases j using Fin.cases with
    | zero => rw [pd_spat_zero (differentiableAt_pi.mp h i), affA_succ_zero]
    | succ j => rw [pd_spat_succ (differentiableAt_pi.mp h i), affA_succ_succ]; rfl

theorem rise_time (h : ContDiffAt ℝ ∞ F (spat p)) :
    fderiv ℝ (rise F) p vector = vector := by
  ext i
  rw [vector, ← jacMat_apply_eq ((rise_smooth h).differentiableAt (by simp)),
    rise_jac (h.differentiableAt (by simp))]
  fin_cases i <;> simp [affA]

def Fields.metric (A : Fields) (α : Form) : Spacetime := stat4 A.V α A.γ

theorem rise_metric {A B : Fields} {α β : Form}
    (h : DifferentiableAt ℝ F (spat p))
    (hg : pullMetric F B.γ (spat p) = A.γ (spat p))
    (hv : A.V (spat p) = B.V (F (spat p))) (hn : B.V (F (spat p)) ≠ 0)
    (ha : α (spat p) = pullForm F β (spat p)) :
    pullMetric (rise F) (B.metric β) p = A.metric α p := by
  rw [pullMetric, rise_jac h, Fields.metric, Fields.metric, stat4, stat4, spat_rise,
    affA_conj one_ne_zero hn, hv, ha, ← hg]
  simp [pullForm, pullMetric]

theorem rise_tends {a b : Filter Point} (h : Tendsto F a b) :
    Tendsto (rise F) (comap spat a) (comap spat b) := by
  rw [tendsto_comap_iff]
  simp only [Function.comp_def, spat_rise]
  exact h.comp tendsto_comap

theorem rise_inverse {a : Filter Point} (h : L ∘ F =ᶠ[a] id) :
    rise L ∘ rise F =ᶠ[comap spat a] id := by
  filter_upwards [(tendsto_comap : Tendsto spat (comap spat a) a).eventually h] with x hx
  change L (F (spat x)) = spat x at hx
  change rise L (rise F x) = x
  rw [rise, zero_rise, spat_rise, hx]
  ext i
  cases i using Fin.cases <;> simp [spat]

theorem spatial_link {a b : Filter Point}
    (hf : Tendsto F a b) (hl : Tendsto L b a) (h1 : L ∘ F =ᶠ[a] id)
    (h2 : F ∘ L =ᶠ[b] id)
    (hs : ∀ᶠ x in a, ContDiffAt ℝ ∞ F x) (ht : ∀ᶠ x in b, ContDiffAt ℝ ∞ L x)
    (hm : ∀ᶠ p in comap spat a, pullMetric (rise F) h p = g p) :
    Link (comap spat a) (comap spat b) g h (rise F) (rise L) := by
  refine ⟨rise_tends hf, rise_tends hl, rise_inverse h1, rise_inverse h2,
    ?_, ?_, ?_, hm⟩
  · exact (tendsto_comap.eventually hs).mono fun _ ha => rise_smooth ha
  · exact (tendsto_comap.eventually ht).mono fun _ ha => rise_smooth ha
  · exact (tendsto_comap.eventually hs).mono fun _ ha => rise_time ha

end

end StationaryEnds.Punctured
