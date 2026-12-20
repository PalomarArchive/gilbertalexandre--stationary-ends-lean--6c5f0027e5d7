module

public import StationaryEnds.RiemannianAppendix.SardFlat

/-!
# Scalar Sard theorem in finite dimensions

A nonflat stratum lies locally in a regular level of a scalar
derivative. Straighten that level with a map having identity
differential at the chosen point. Restricting its inverse to the
kernel lowers dimension and preserves criticality. A countable
subcover and the flat-stratum estimate finish the induction.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Module


namespace Cut.Sard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m k n : ℕ} {f g : E → ℝ} {x : E} {s : Set E}

/-- A graph parametrization of a regular zero set. -/
theorem graph (hm : 0 < m) (hg : ContDiffAt ℝ m g x) (hd : fderiv ℝ g x ≠ 0) :
    ∃ (K : Submodule ℝ E) (B : K → E), K ≠ ⊤ ∧
      ∀ᶠ y in 𝓝 x, g y = 0 → ∃ a, B a = y ∧ ContDiffAt ℝ m B a := by
  let L := fderiv ℝ g x
  obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp hd
  change L u ≠ 0 at hu
  let v := (L u)⁻¹ • u
  have hv : L v = 1 := by unfold v; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  let A : E → E := fun y => y + (g y - L y) • v
  have hA : ContDiffAt ℝ m A x :=
    contDiffAt_id.add ((hg.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have he : HasFDerivAt A (↑(ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x := by
    have h₁ : HasFDerivAt g L x := (hg.differentiableAt (by exact_mod_cast hm.ne')).hasFDerivAt
    have h₂ := (hasFDerivAt_id (𝕜 := ℝ) x).add ((h₁.sub L.hasFDerivAt).smul_const v)
    simpa only [sub_self,ContinuousLinearMap.zero_smulRight,add_zero] using! h₂
  have hm' : (m:WithTop (WithTop ℕ)) ≠ 0 := by exact_mod_cast hm.ne'
  let B := hA.localInverse he hm'
  have hB : ContDiffAt ℝ m B (A x) := hA.to_localInverse he hm'
  have hinv : ∀ᶠ y in 𝓝 x, B (A y) = y := (hA.hasStrictFDerivAt he hm').eventually_left_inverse
  let K := LinearMap.ker L.toLinearMap
  refine ⟨K,B ∘ K.subtypeL,?_,?_⟩
  · intro h
    have h' : v ∈ K := by rw [h]; trivial
    have h₁ : L v = 0 := h'
    exact one_ne_zero (hv.symm.trans h₁)
  filter_upwards [hinv,hA.continuousAt (hB.eventually (by simp))] with y hy hc
  intro hgy
  have hy' : A y ∈ K := by
    change L (A y) = 0
    dsimp only [A]
    rw [map_add,map_smul,hv,smul_eq_mul,hgy]
    ring
  change ContDiffAt ℝ m B (A y) at hc
  exact ⟨⟨A y,hy'⟩,hy,hc.comp (⟨A y,hy'⟩:K) K.subtypeL.contDiff.contDiffAt⟩

theorem local_null (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, volume (f '' t) = 0) :
    volume (f '' s) = 0 := by
  choose! t ht hz using h
  obtain ⟨u,hus,huc,hu⟩ := TopologicalSpace.countable_cover_nhdsWithin ht
  refine measure_mono_null (image_mono hu) ?_
  rw [image_iUnion₂,measure_biUnion_null_iff huc]
  exact fun x hx => hz x (hus hx)

/-- Sard's assertion at a given dimension and differentiability order. -/
def NullCritical (n m : ℕ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    finrank ℝ V ≤ n → ∀ (u : V → ℝ) (t : Set V),
      (∀ y ∈ t, ContDiffAt ℝ m u y) → (∀ y ∈ t, fderiv ℝ u y = 0) → volume (u '' t) = 0

theorem stratum_null (hn : finrank ℝ E ≤ n+1) (hm : 0 < m) (ih : NullCritical n m)
    (hf : ∀ x ∈ s, ContDiffAt ℝ (m+(k+1) : ℕ) f x) (h : ∀ x ∈ s, Flat (k+1) f x)
    (h' : ∀ x ∈ s, ¬Flat (k+2) f x) : volume (f '' s) = 0 := by
  apply local_null
  intro x hx
  obtain ⟨g,hg,hd,hz⟩ := regular_equation hm (hf x hx) (h x hx) (h' x hx)
  obtain ⟨K,B,hK,hB⟩ := graph hm hg hd
  have hk : finrank ℝ K ≤ n := Nat.le_of_lt_succ ((Submodule.finrank_lt hK).trans_le hn)
  let t := {a : K | B a ∈ s ∧ ContDiffAt ℝ m B a}
  have hi : ∀ a ∈ t, ContDiffAt ℝ m f (B a) := fun a ha =>
    (hf _ ha.1).of_le (by exact_mod_cast Nat.le_add_right m (k+1))
  have hzero : volume ((f ∘ B) '' t) = 0 := by
    refine ih hk (f ∘ B) t (fun a ha => (hi a ha).comp _ ha.2) ?_
    intro a ha
    have h₁ : fderiv ℝ f (B a) = 0 := by
      have h₂ := h _ ha.1
      rw [Flat] at h₂
      exact h₂.1
    have hm' : (m:WithTop ℕ∞) ≠ 0 := by exact_mod_cast hm.ne'
    rw [fderiv_comp _ ((hi a ha).differentiableAt hm') (ha.2.differentiableAt hm'),h₁,
      ContinuousLinearMap.zero_comp]
  refine ⟨B '' t,?_,by rwa [← image_comp]⟩
  filter_upwards [self_mem_nhdsWithin,hB.filter_mono nhdsWithin_le_nhds] with y hy hy'
  obtain ⟨a,ha,hc⟩ := hy' (hz y (h _ hy))
  exact ⟨a,⟨ha.symm ▸ hy,hc⟩,ha⟩

theorem flat_or_regular {k : ℕ} {s : Set E} (hn : finrank ℝ E ≤ n+1) (hm : 0 < m) (ih : NullCritical n m)
    (hf : ∀ x ∈ s, ContDiffAt ℝ (m+(n+1) : ℕ) f x)
    (h : ∀ x ∈ s, Flat (k+1) f x) : volume (f '' s) = 0 := by
  by_cases hk : n+1 ≤ k
  · apply flat_null (k := n+2) (by omega)
    · exact fun x hx => (hf x hx).of_le (by exact_mod_cast (show n+2 ≤ m+(n+1) by omega))
    intro x hx
    have hp : ∀ i j : ℕ, i ≤ j → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
        ∀ g : E → V, Flat j g x → Flat i g x := by
      intro i
      induction i with
      | zero => intros; rw [Flat]; trivial
      | succ i ih' =>
        rintro (_|j) hij V _ _ g hh
        · omega
        rw [Flat] at hh ⊢
        exact ⟨hh.1,ih' j (by omega) _ _ hh.2⟩
    exact hp _ _ (by omega : n+2 ≤ k+1) _ _ (h x hx)
  let t := {x | x ∈ s ∧ Flat (k+2) f x}
  have ht : volume (f '' t) = 0 :=
    flat_or_regular (k := k+1) (s := t) hn hm ih (fun _ hx => hf _ hx.1) (fun _ hx => hx.2)
  have hu : volume (f '' (s \ t)) = 0 := by
    refine stratum_null (k := k) hn hm ih ?_ (fun _ hx => h _ hx.1)
      (fun _ hx ht' => hx.2 ⟨hx.1,ht'⟩)
    exact fun x hx => (hf x hx.1).of_le (by
      exact_mod_cast (show m+(k+1) ≤ m+(n+1) by omega))
  have he : s = t ∪ (s \ t) := (union_sdiff_cancel (fun _ hx => hx.1 : t ⊆ s)).symm
  rw [he,image_union]
  exact measure_union_null ht hu
termination_by n+1-k

/-- A finite differentiability order sufficient for this induction. -/
def order : ℕ → ℕ
  | 0 => 1
  | n+1 => order n + (n+1)

theorem order_pos (n : ℕ) : 0 < order n := by
  induction n <;> rw [order] <;> omega

theorem critical_null (n : ℕ) : NullCritical n (order n) := by
  induction n with
  | zero =>
    intro V _ _ _ hn u t hf hd
    refine flat_null (k := 1) (by omega) hf ?_
    exact fun x hx => by rw [Flat]; exact ⟨hd x hx,by rw [Flat]; trivial⟩
  | succ n ih =>
    intro V _ _ _ hn u t hf hd
    refine flat_or_regular (k := 0) hn (order_pos n) ih hf ?_
    exact fun x hx => by rw [Flat]; exact ⟨hd x hx,by rw [Flat]; trivial⟩

/-- The critical values of a smooth scalar function on a
finite-dimensional real normed space form a Lebesgue null set. -/
theorem sard (hf : ∀ x ∈ s, ContDiffAt ℝ (order (finrank ℝ E)) f x) :
    volume (f '' {x | x ∈ s ∧ fderiv ℝ f x = 0}) = 0 :=
  critical_null _ le_rfl f _ (fun _ hx => hf _ hx.1) (fun _ hx => hx.2)


end Cut.Sard

end StationaryEnds.RiemannianAppendix
