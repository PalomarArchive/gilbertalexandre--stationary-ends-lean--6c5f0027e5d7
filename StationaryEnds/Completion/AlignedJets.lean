module

public import StationaryEnds.Completion.TransitionJets
public import StationaryEnds.RiemannianAppendix.BlowdownJets

/-! # All-order estimates for the aligned annular interpolants

The local convergence hypothesis is on the original rescaled metrics.
Estimates for the transition and for the glued coordinate map follow
from the differentiated metric identity and the fixed cutoff function.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric RiemannianAppendix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {ι : Type} {L : Filter ι} {x : ι → E3} {g : E3 → Bil3}

/-- The selected dyadic charts retain their increasing derivative budget. -/
def AnnularControl (g : E3 → Bil3) (A : ShellChain) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ j, Blowdown.Jets g (k j) (A.S j) (A.e j)

theorem AnnularControl.drop {A : ShellChain} (h : AnnularControl g A) (n : ℕ) :
    AnnularControl g (A.drop n) := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨fun j => k (n+j),hk.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j n) tendsto_id),?_⟩
  intro j
  rw [A.S_drop]
  exact he (n+j)

private theorem budget_limit : Tendsto chartError atTop (𝓝 0) := by
  unfold chartError
  simpa only [zero_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (1000:ℝ)

theorem AnnularControl.align {A : ShellChain} (h : AnnularControl g A) :
    ∃ (B : AlignedChain g), B.A.r = A.r ∧ AnnularControl g B.A := by
  obtain ⟨k,hk,he⟩ := h
  have hs : A.Smooth g (chartError ∘ k) := ⟨fun j => (he j).1, budget_limit.comp hk⟩
  obtain ⟨B,n,hB⟩ := hs.align
  refine ⟨B,?_⟩
  rw [hB]
  exact ⟨rfl,AnnularControl.drop ⟨k,hk,he⟩ n⟩

noncomputable def modelMetric (g : E3 → Bil3) (A : ShellChain) (j : ℕ) : E3 → Bil3 :=
  scaledPullback g (A.S j) (A.e j).F

theorem AnnularControl.model {A : ShellChain} (h : AnnularControl g A)
    (hg : ContDiff ℝ ∞ g) {j : ι → ℕ} (hj : Tendsto j L atTop)
    (hx : ∀ᶠ i in L, ‖x i‖ ∈ Ioo (1/8:ℝ) 16) (n : ℕ) :
    Jet L x n true (fun i u => modelMetric g A (j i) u - flatForm) := by
  obtain ⟨k,hk,he⟩ := h
  apply Jet.of_iterated
  · filter_upwards [hx] with i hi
    have hf := (he (j i)).1.forward _ ((A.e (j i)).source _ hi.1 hi.2)
    exact ((Blowdown.smooth_pullback hg hf).of_le (by simp)).sub contDiffAt_const
  · intro m hm
    apply Rate.of_limit
    refine squeeze_zero_norm' ?_ (budget_limit.comp (hk.comp hj))
    filter_upwards [hx,(hk.comp hj).eventually_ge_atTop m] with i hi hmi
    exact (he (j i)).2 m hmi (x i) ⟨hi.1.le,hi.2.le⟩

theorem rotation_rate (L : Filter ι) (O : ι → Ortho3) :
    Rate L false (fun i => asCLM (O i)) := by
  apply Rate.of_bound (C:=1) zero_le_one
  refine Eventually.of_forall fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro v
  simp [asCLM_apply]

theorem cutoff_jet (hx : ∀ᶠ i in L, 1 ≤ ‖x i‖ ∧ ‖x i‖ ≤ 3) (n : ℕ) :
    Jet L x n false (fun _ => shellCutoff) := by
  apply Jet.of_iterated
  · exact hx.mono fun _ h => (smooth_shellCutoff (zero_lt_one.trans_le h.1)).of_le (by simp)
  intro j _
  have hc : IsCompact {u : E3 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3} := by
    simpa only [closedAnnulus, dist_zero_right] using isCompact_closedAnnulus (0 : E3) 1 3
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j shellCutoff)
    (fun _ hu => ((smooth_shellCutoff (zero_lt_one.trans_le hu.1)).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt)
  exact Rate.of_bound (le_max_left 0 C) (hx.mono fun _ h => (hC _ h).trans (le_max_right _ _))

theorem half_transition (A : ShellChain) (j : ℕ) (u : E3) :
    (1/2 : ℝ) • A.T j u = A.nextCoord j u := by
  change (1/2 : ℝ) • (2:ℝ) • A.nextCoord j u = _
  rw [smul_smul]; norm_num

variable {B : AlignedChain g} {j : ι → ℕ}

theorem AnnularControl.transition (h : AnnularControl g B.A)
    (hg : ContDiff ℝ ∞ g) (hj : Tendsto j L atTop)
    (hx : ∀ᶠ i in L, 29/20 ≤ ‖x i‖ ∧ ‖x i‖ < 3) (n : ℕ) :
    Jet L x n true (fun i u => B.A.T (j i) u - asCLM (B.O (j i)) u) := by
  refine transition_jet (g := fun i => modelMetric g B.A (j i))
    (h := fun i => modelMetric g B.A (j i + 1)) ?_ ?_ ?_ ?_ ?_ ?_ n
  · filter_upwards [hx] with i hi
    have h₀ : 7/10 < ‖x i‖ := lt_of_lt_of_le (by norm_num) hi.1
    filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds h₀ hi.2)] with u hu
    have he : (fun z => modelMetric g B.A (j i + 1) ((1/2:ℝ) • B.A.T (j i) z)) =
        modelMetric g B.A (j i+1) ∘ B.A.nextCoord (j i) := by
      funext z; rw [half_transition]; rfl
    rw [he]
    exact ⟨B.smooth.smooth_T _ hu.1.le hu.2.le,B.smooth.identity _ hu.1.le hu.2.le,
      _,_,B.smooth.near_metrics _ hu.1.le hu.2.le⟩
  · exact h.model hg hj (hx.mono fun _ hi => ⟨lt_of_lt_of_le (by norm_num) hi.1,
      hi.2.trans (by norm_num)⟩)
  · apply h.model hg ((tendsto_add_atTop_nat 1).comp hj)
    filter_upwards [hx] with i hi
    rw [half_transition]
    have hn := (B.A.transfer_model (j i) (le_trans (by norm_num) hi.1) hi.2.le).2.2
    exact ⟨lt_trans (by norm_num) hn.1,hn.2.trans (by norm_num)⟩
  · apply Rate.of_bound (C:=4) (by norm_num)
    filter_upwards [hx] with i hi
    have hn := (abs_le.mp (B.A.norm_T (j i) (le_trans (by norm_num) hi.1) hi.2.le)).2
    linarith [B.A.small (j i),B.A.small (j i+1),hi.2]
  · apply squeeze_zero_norm' _ (B.fits.η_limit.comp hj)
    exact hx.mono fun i hi => B.fits.zero (j i) (x i) hi.1 hi.2.le
  · apply squeeze_zero_norm' _ (B.fits.d_limit.comp hj)
    exact hx.mono fun i hi => B.fits.deriv (j i) (x i) (le_trans (by norm_num) hi.1) hi.2.le

theorem AnnularControl.blend (h : AnnularControl g B.A)
    (hg : ContDiff ℝ ∞ g) (hj : Tendsto j L atTop)
    (hx : ∀ᶠ i in L, 29/20 ≤ ‖x i‖ ∧ ‖x i‖ < 3) (n : ℕ) :
    Jet L x n true (fun i u => B.blend (j i) u - asCLM (B.Q (j i)) u) := by
  have hc := cutoff_jet (x:=x) (hx.mono fun _ hi => ⟨le_trans (by norm_num) hi.1,hi.2.le⟩) n
  have ht := h.transition (B:=B) hg hj hx n
  have hQ := Jet.const (rotation_rate L (fun i => B.Q (j i+1))) x n
  apply (hc.bilinear (hQ.clm_apply ht) (ContinuousLinearMap.lsmul ℝ ℝ)).congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun u => ?_
  simp only [AlignedChain.blend,asCLM_apply,add_sub_cancel_left,ContinuousLinearMap.lsmul_apply]

theorem Jet.zero_or {f f' : ι → E3 → E3} {x' : ι → E3} {n : ℕ}
    (hf : Jet L x' n true f')
    (he : ∀ᶠ i in L, (f i =ᶠ[𝓝 (x i)] (0:E3 → E3)) ∨
      (x i = x' i ∧ f i =ᶠ[𝓝 (x i)] f' i)) :
    Jet L x n true f := by
  apply of_iterated
  · filter_upwards [hf.smooth,he] with i hs hi
    rcases hi with h | ⟨hx,h⟩
    · exact contDiffAt_const.congr_of_eventuallyEq h
    · rw [← hx] at hs
      exact hs.congr_of_eventuallyEq h
  intro j hj
  apply (hf.iterated j hj).of_norm_le
  filter_upwards [he] with i hi
  rcases hi with h | ⟨hx,h⟩
  · rw [(h.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact norm_nonneg _
  · rw [(h.iteratedFDeriv ℝ j).eq_of_nhds,hx]

/-- The global coordinate map in each rescaled model chart. -/
noncomputable def alignedModel (B : AlignedChain g) (j : ℕ) (u : E3) : E3 :=
  (B.A.S j)⁻¹ • B.atlas.glued ((B.A.e j).F u)

theorem model_point {p : E3} {k : ℕ}
    (hl : 5/4 ≤ B.A.r p / B.A.S k) (hu : B.A.r p / B.A.S k < 5/2) :
    p ∈ (B.A.e k).F.target ∧
      1 ≤ ‖(B.A.e k).F.symm p‖ ∧ ‖(B.A.e k).F.symm p‖ < 3 := by
  have he := (B.bands k p (by linarith) hu.le).1
  have hr := abs_le.mp ((B.A.radial_at k p he).trans (B.A.small k))
  exact ⟨he,by linarith,by linarith⟩

theorem AnnularControl.aligned (h : AnnularControl g B.A)
    (hg : ContDiff ℝ ∞ g) (hj : Tendsto j L atTop) {p : ι → E3}
    (hp : ∀ᶠ i in L, B.A.r (p i) / B.A.S (j i) ∈ Ico (5/4:ℝ) (5/2)) (n : ℕ) :
    Jet L (fun i => (B.A.e (j i)).F.symm (p i)) n true
      (fun i u => alignedModel B (j i) u - asCLM (B.Q (j i)) u) := by
  let v : ι → E3 := fun i => (B.A.e (j i)).F.symm (p i)
  let v₀ := (2:ℝ) • EuclideanSpace.single (0:Fin 3) (1:ℝ)
  have hv₀ : ‖v₀‖ = 2 := by simp [v₀,norm_smul]
  let u : ι → E3 := fun i => if 29/20 ≤ ‖v i‖ then v i else v₀
  have hu : ∀ᶠ i in L, 29/20 ≤ ‖u i‖ ∧ ‖u i‖ < 3 := by
    filter_upwards [hp] with i hi
    have hm := model_point (B:=B) hi.1 hi.2
    unfold u
    split
    · exact ⟨by assumption,hm.2.2⟩
    · rw [hv₀]; norm_num
  apply (h.blend (B:=B) hg hj hu n).zero_or
  filter_upwards [hp] with i hi
  have hl := B.local_model (j i) hi.1 hi.2
  have hn := (B.A.S_pos (j i)).ne'
  rcases hl with he | ⟨h₁,_,he⟩
  · left
    filter_upwards [he] with z hz
    change B.atlas.glued ((B.A.e (j i)).F z) = B.A.S (j i) • asCLM (B.Q (j i)) z at hz
    rw [alignedModel,hz,inv_smul_smul₀ hn,sub_self]
    rfl
  · right
    refine ⟨(ite_eq_left (show 29/20 ≤ ‖v i‖ from h₁)).symm,?_⟩
    filter_upwards [he] with z hz
    change B.atlas.glued ((B.A.e (j i)).F z) = B.A.S (j i) • B.blend (j i) z at hz
    rw [alignedModel,hz,inv_smul_smul₀ hn]

end StationaryEnds.Completion
