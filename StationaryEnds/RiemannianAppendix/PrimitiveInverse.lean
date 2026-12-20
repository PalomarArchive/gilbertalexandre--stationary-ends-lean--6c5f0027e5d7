module

public import StationaryEnds.RiemannianAppendix.PrimitiveFrame

/-!
# Local inverses and smooth inverses of triangular maps

A transverse flow will be reparametrized by its level value.
The corresponding change of variables keeps the first factor fixed.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Primitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem local_inverse {F : E → E} (hs : ContDiff ℝ 2 F) {x : E}
    (hi : Function.Injective (fderiv ℝ F x)) :
    ∃ G : E → E, G (F x) = x ∧ ContDiffAt ℝ 2 G (F x) ∧
      ∀ᶠ y in 𝓝 (F x), F (G y) = y := by
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F x).toLinearMap hi).toContinuousLinearEquiv
  have hd : HasFDerivAt F (L : E →L[ℝ] E) x := (hs.differentiable (by simp) x).hasFDerivAt
  have h₁ := hs.contDiffAt.hasStrictFDerivAt hd (by simp)
  let e := h₁.toOpenPartialHomeomorph F
  have hx : x ∈ e.source := h₁.mem_toOpenPartialHomeomorph_source
  have hy : F x ∈ e.target := e.map_source hx
  refine ⟨e.symm,e.left_inv hx,?_,?_⟩
  · have he : e.symm (F x) = x := e.left_inv hx
    exact e.contDiffAt_symm hy (he.symm ▸ hd) hs.contDiffAt
  filter_upwards [e.open_target.mem_nhds hy] with y hy' using e.right_inv hy'


theorem inverse_smooth {F G : E → E} (hs : ContDiff ℝ 2 F)
    (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F) :
    ContDiff ℝ 2 G := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x,rfl⟩ := hr.surjective y
  obtain ⟨H,_,hd,he⟩ := local_inverse hs (hi x)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  exact hl.injective ((hr z).trans hz.symm)

theorem above_of_deriv {f : ℝ → ℝ} {ε : ℝ} (hd : Differentiable ℝ f) (hε : 0 < ε)
    (hh : ∀ t, ε ≤ deriv f t) : Function.Bijective f := by
  refine ⟨(strictMono_of_deriv_pos (fun t => hε.trans_le (hh t))).injective,?_⟩
  intro y
  let r := |y - f 0| / ε
  have hr : 0 ≤ r := by unfold r; positivity
  have h (x y : ℝ) (hxy : x ≤ y) : ε * (y-x) ≤ f y - f x :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).mul_sub_le_image_sub_of_le_deriv
      hd.continuous.continuousOn hd.differentiableOn (fun _ _ => hh _) _ (mem_univ _) _
      (mem_univ _) hxy
  have he : ε * r = |y - f 0| := mul_div_cancel₀ _ hε.ne'
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (neg_le_self hr) hd.continuous.continuousOn
    (show y ∈ Icc (f (-r)) (f r) from
      ⟨by linarith [h (-r) 0 (neg_nonpos.mpr hr),neg_le_abs (y - f 0)],
        by linarith [h 0 r hr, le_abs_self (y - f 0)]⟩)
  exact ⟨z,hz⟩


omit [FiniteDimensional ℝ E] in
theorem vertical_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : E × ℝ → V} {x : E} {t : ℝ} (hd : DifferentiableAt ℝ F (x,t)) :
    fderiv ℝ F (x,t) (0,1) = deriv (fun s => F (x,s)) t :=
  (hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).deriv.symm

omit [FiniteDimensional ℝ E] in
theorem vertical_injective {f : E × ℝ → ℝ} {x : E} {t : ℝ}
    (hd : DifferentiableAt ℝ f (x,t)) (hn : deriv (fun s => f (x,s)) t ≠ 0) :
    Function.Injective (fderiv ℝ (fun p : E × ℝ => (p.1,f p)) (x,t)) := by
  let L := fderiv ℝ f (x,t)
  have he : L (0,1) ≠ 0 := (vertical_deriv hd).trans_ne hn
  have hh := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk hd.hasFDerivAt
  suffices h : Function.Injective ((ContinuousLinearMap.fst ℝ E ℝ).prod L) by
    rw [← hh.fderiv] at h
    exact h
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ hv
  have hu : u = 0 := congrArg Prod.fst hv
  subst u
  have hz : L (0,v) = 0 := congrArg Prod.snd hv
  rw [show ((0,v):E × ℝ) = v • (0,1) by simp,map_smul,smul_eq_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_right he]
  rfl


theorem vertical_inverse {f : E × ℝ → ℝ} {ε : ℝ} (hf : ContDiff ℝ 2 f)
    (hε : 0 < ε) (hl : ∀ x t, ε ≤ deriv (fun s => f (x,s)) t) :
    ∃ b : E × ℝ → ℝ, ContDiff ℝ 2 b ∧
      (∀ x t, f (x,b (x,t)) = t) ∧ (∀ x t, b (x,f (x,t)) = t) := by
  have hb (x : E) : Function.Bijective (fun t => f (x,t)) :=
    above_of_deriv ((hf.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable (by simp)) hε (hl x)
  choose B hB using fun x => (hb x).surjective
  let b : E × ℝ → ℝ := fun p => B p.1 p.2
  have h₁ (x t) : f (x,b (x,t)) = t := hB _ _
  have h₂ (x t) : b (x,f (x,t)) = t := (hb x).injective (h₁ _ _)
  have hs : ContDiff ℝ 2 (fun p : E × ℝ => (p.1,b p)) :=
    inverse_smooth (F := fun p => (p.1,f p)) (contDiff_fst.prodMk hf)
      (fun p => vertical_injective (hf.differentiable (by simp) p) (hε.trans_le (hl p.1 p.2)).ne')
      (fun p => Prod.ext rfl (h₂ _ _)) (fun p => Prod.ext rfl (h₁ _ _))
  exact ⟨b,hs.snd,h₁,h₂⟩

end Cut.Primitive

end StationaryEnds.RiemannianAppendix
