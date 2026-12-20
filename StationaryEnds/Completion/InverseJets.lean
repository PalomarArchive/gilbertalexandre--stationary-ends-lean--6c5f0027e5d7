module

public import StationaryEnds.Completion.AlignedJets

/-! # Inverse jets and convergence of the rescaled inverse pullbacks

The moving rescaled basepoint lies in the target of a local inverse.
The derivative of the inverse has the same estimates as the derivative
of the forward map, with the inverse orthogonal matrix as leading term.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric RiemannianAppendix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {ι : Type} {L : Filter ι} {x y : ι → E3} {n : ℕ}
  {F G : ι → E3 → E3} {O : ι → Ortho3}

theorem Jet.change_point {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : Bool} {f : ι → E3 → Y} (h : Jet L x n c f) (he : x =ᶠ[L] y) :
    Jet L y n c f := by
  refine Jet.of_iterated ?_ fun j hj => (h.iterated j hj).congr ?_
  · filter_upwards [h.smooth,he] with i hi hi'
    rwa [← hi']
  · filter_upwards [he] with i hi
    rw [hi]

/-- The forward and inverse maps are inverse on open neighborhoods, not
only on the selected points. -/
structure InverseFamily (L : Filter ι) (y : ι → E3) (F G : ι → E3 → E3) (O : ι → Ortho3) : Prop where
  point : Rate L false (fun i => G i (y i))
  close : ∀ n, Jet L (fun i => G i (y i)) n true (fun i u => F i u - asCLM (O i) u)
  inverse : ∀ᶠ i in L, ∀ᶠ z in 𝓝 (y i), DifferentiableAt ℝ (G i) z ∧
    DifferentiableAt ℝ (F i) (G i z) ∧ G i ∘ F i =ᶠ[𝓝 (G i z)] id ∧ F i (G i z) = z

namespace InverseFamily

variable (h : InverseFamily L y F G O)

include h

theorem linear (n : ℕ) :
    Jet L (fun i => G i (y i)) n true (fun i u => fderiv ℝ (F i) u - asCLM (O i)) := by
  apply (h.close (n+1)).derivative.congr
  filter_upwards [(h.close (n+1)).smooth] with i hi
  filter_upwards [hi.eventually (by simp)] with u hu
  have hd := ((hu.differentiableAt (by simp)).hasFDerivAt.add (asCLM (O i)).hasFDerivAt).fderiv
  rw [show (fun y => F i y - asCLM (O i) y) + ⇑(asCLM (O i)) = F i by funext; simp] at hd
  exact (eq_sub_iff_add_eq.mpr hd.symm)

theorem two_sided :
    ∀ᶠ i in L, ∀ᶠ z in 𝓝 (y i), fderiv ℝ (F i) (G i z) * fderiv ℝ (G i) z = 1 ∧
      fderiv ℝ (G i) z * fderiv ℝ (F i) (G i z) = 1 := by
  filter_upwards [h.inverse] with i hi
  have he : F i ∘ G i =ᶠ[𝓝 (y i)] id := hi.mono fun _ h => h.2.2.2
  filter_upwards [hi,he.eventuallyEq_nhds] with z hz hfg
  obtain ⟨hg,hf,hgf,hz⟩ := hz
  constructor
  · have hd := hfg.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp _ hf hg,fderiv_id] at hd
    exact hd
  · have hg' : DifferentiableAt ℝ (G i) (F i (G i z)) := by rw [hz]; exact hg
    have hd := hgf.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp _ hg' hf,hz,fderiv_id] at hd
    exact hd

theorem inverse_derivative :
    ∀ᶠ i in L, ∀ᶠ z in 𝓝 (y i), IsUnit (fderiv ℝ (F i) (G i z)) ∧
      Ring.inverse (fderiv ℝ (F i) (G i z)) = fderiv ℝ (G i) z := by
  filter_upwards [h.two_sided] with i hi
  filter_upwards [hi] with z hz
  let u : SpatialEndˣ := ⟨_,_,hz.1,hz.2⟩
  exact ⟨⟨u,rfl⟩,Ring.inverse_unit u⟩

theorem first_bound :
    Rate L false (fun i => fderiv ℝ (G i) (y i)) := by
  have ht := (h.linear 0).rate.small rfl
  apply Rate.of_bound (C:=2) (by norm_num)
  filter_upwards [h.two_sided,
    ht.eventually (closedBall_mem_nhds 0 (show (0:ℝ) < 1/2 by norm_num))] with i hi hb
  let A := fderiv ℝ (F i) (G i (y i))
  let B := fderiv ℝ (G i) (y i)
  have hA : ‖A - asCLM (O i)‖ ≤ 1/2 := by simpa using hb
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have he : A (B v) = v := DFunLike.congr_fun hi.self_of_nhds.1 v
  have ha := (A - asCLM (O i)).le_of_opNorm_le hA (B v)
  rw [sub_apply,he,asCLM_apply,norm_sub_rev] at ha
  have hm := norm_le_norm_sub_add (O i (B v)) v
  rw [(O i).norm_map] at hm
  change ‖B v‖ ≤ _
  linarith

theorem forward (hg : Jet L y n false G) :
    Jet L y n true (fun i z => fderiv ℝ (F i) (G i z) - asCLM (O i)) :=
  (h.linear n).comp (f:=G) hg

theorem inverse_step (hg : Jet L y n false G) :
    Jet L y n false (fun i => fderiv ℝ (G i)) := by
  let : CompleteSpace SpatialEnd := FiniteDimensional.completeSpace ℝ SpatialEnd
  have hf := (h.forward hg).of_difference (rotation_rate L O)
  have hu := h.inverse_derivative.mono fun _ hi => hi.self_of_nhds.1
  have hb := h.first_bound.congr
    (show (fun i => fderiv ℝ (G i) (y i)) =ᶠ[L]
      (fun i => Ring.inverse (fderiv ℝ (F i) (G i (y i)))) from
      h.inverse_derivative.mono fun _ hi => hi.self_of_nhds.2.symm)
  apply (hf.ring_inverse hu hb).congr
  exact h.inverse_derivative.mono fun _ hi => hi.mono fun _ hz => hz.2

theorem inverse_jet (n : ℕ) : Jet L y n false G := by
  induction n with
  | zero =>
    rw [Jet]
    refine ⟨?_,h.point,trivial⟩
    filter_upwards [h.inverse] with i hi
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,hi,fun _ hz => hz.1.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    exact Jet.succ (h.inverse.mono fun _ hi => hi.mono fun _ hz => hz.1)
      h.point (h.inverse_step ih)

theorem inverse_close (n : ℕ) :
    Jet L y n true (fun i z => fderiv ℝ (G i) z - asCLM (O i).symm) := by
  have hi := h.inverse_jet n
  have hr := Jet.const (rotation_rate L (fun i => (O i).symm)) y n
  apply (hr.clm_comp ((h.forward hi).neg.clm_comp (h.inverse_step hi))).congr
  filter_upwards [h.two_sided] with i he
  filter_upwards [he] with z hz
  ext1 v
  have hv : fderiv ℝ (F i) (G i z) (fderiv ℝ (G i) z v) = v := DFunLike.congr_fun hz.1 v
  simp only [ContinuousLinearMap.comp_apply,sub_apply,hv,
    asCLM_apply,map_sub,LinearIsometryEquiv.symm_apply_apply,neg_sub]

theorem pullback {g : ι → E3 → Bil3}
    (hg : Jet L (fun i => G i (y i)) n true (fun i u => g i u - flatForm)) :
    Jet L y n true (fun i z => pullForm (g i) (G i) z - flatForm) := by
  apply Jet.test
  intro a
  apply Jet.test
  intro b
  have hi := h.inverse_jet n
  have hd := h.inverse_step hi
  have he := h.inverse_close n
  have hk := hg.comp (f:=G) hi
  have hu := (hk.clm_apply (hd.eval a)).clm_apply (hd.eval b)
  have hv := (he.eval a).bilinear (hd.eval b) flatForm
  have hw := ((Jet.const (rotation_rate L (fun i => (O i).symm)) y n).eval a).bilinear
    (he.eval b) flatForm
  apply ((hu.add hv).add hw).congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun z => ?_
  have hp : flatForm (asCLM (O i).symm a) (asCLM (O i).symm b) = flatForm a b :=
    (O i).symm.inner_map_map a b
  simp only [sub_apply,Function.comp_apply,map_sub,pullForm_apply,hp]
  ring

end InverseFamily

end StationaryEnds.Completion
