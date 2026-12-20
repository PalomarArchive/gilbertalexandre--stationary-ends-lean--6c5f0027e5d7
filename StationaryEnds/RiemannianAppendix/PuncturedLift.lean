module

public import StationaryEnds.RiemannianAppendix.CutSeparation

/-!
# The circle lift on an ordinary annulus

Cover punctured three-space by the two complements of opposite closed
rays. These open sets are star-convex. Their intersection is the
connected complement of a line, so the normalized lifts agree. Radial
clamping now gives a lift for any continuous circle map on a closed
annulus in an arbitrary homeomorphic copy of Euclidean space.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric Module


namespace Cut

variable {X : Type*} [MetricSpace X] {A B : Set X} {f : X → Circle}

/-- A real determination on a specified set. -/
def RealLift (A : Set X) (f : X → Circle) : Prop :=
  ∃ u : X → ℝ, ContinuousOn u A ∧ ∀ x ∈ A, (u x : Circle) = f x

theorem RealLift.zero (h : RealLift A f) {Y : Type*} [MetricSpace Y]
    {b : Y → X} (hb : Continuous b) (hm : range b ⊆ A) (g : C(Y,Circle))
    (hg : ∀ y, g y = f (b y)) (γ : RectLoop Y) : winding g γ = 0 := by
  obtain ⟨u,hu,he⟩ := h
  have hw : Lift γ.path g (u ∘ b ∘ γ.path) 0 1 :=
    ⟨(hu.comp_continuous hb (fun y => hm (mem_range_self y))).comp_continuousOn γ.continuous,
      fun t _ => (he _ (hm (mem_range_self _))).trans (hg _).symm⟩
  apply Int.cast_injective (α := ℝ)
  rw [winding_eq _ _ hw]
  simp [γ.closed]

theorem RealLift.union (ha : IsOpen A) (hb : IsOpen B) (h : IsConnected (A ∩ B))
    (h₁ : RealLift A f) (h₂ : RealLift B f) : RealLift (A ∪ B) f := by
  classical
  obtain ⟨u,hu,heu⟩ := h₁
  obtain ⟨v,hv,hev⟩ := h₂
  obtain ⟨x,hx,hx'⟩ := h.nonempty
  let w := fun y => v y + (u x - v x)
  have hw : ContinuousOn w B := hv.add continuousOn_const
  have hew (y : X) (hy : y ∈ B) : (w y : Circle) = f y := by
    unfold w
    rw [AddCircle.coe_add,AddCircle.coe_sub,hev y hy,heu x hx,hev x hx',sub_self,add_zero]
  have heq : EqOn u w (A ∩ B) := by
    have : PreconnectedSpace ↥(A ∩ B) := isPreconnected_iff_preconnectedSpace.mp h.isPreconnected
    have hh := (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
      (hu.mono (inter_subset_left (t := B))).domRestrict
      (hw.mono (inter_subset_right (s := A))).domRestrict
      (funext fun y => (heu _ y.property.1).trans (hew _ y.property.2).symm) ⟨x,hx,hx'⟩
      (show u x = w x by unfold w; ring)
    exact fun y hy => congrFun hh ⟨y,hy⟩
  have ha' := A.piecewise_eqOn u w
  have hb' : EqOn (A.piecewise u w) w B := by
    intro y hy
    by_cases h : y ∈ A
    · exact (ha' h).trans (heq ⟨h,hy⟩)
    exact A.piecewise_eqOn_compl u w h
  refine ⟨_,(hu.congr ha').union_of_isOpen (hw.congr hb') ha hb,fun y hy => ?_⟩
  rcases hy with hy|hy
  · rw [ha' hy,heu _ hy]
  · rw [hb' hy,hew _ hy]

theorem RealLift.contractible [LocallyPathConnectedSpace X] [ContractibleSpace A] (ha : IsOpen A) (hf : ContinuousOn f A) :
    RealLift A f := by
  classical
  have := ha.locallyPathConnectedSpace
  let g : C(A,Circle) := ⟨_,hf.domRestrict⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (g x)
  obtain ⟨u,⟨_,he⟩,_⟩ :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts g x t ht
  let v := fun y => if h : y ∈ A then u ⟨y,h⟩ else t
  have hv : A.domRestrict v = u := funext fun y => by simp [v]
  refine ⟨v,continuousOn_iff_continuous_domRestrict.mpr (hv.symm ▸ u.continuous),fun y hy => ?_⟩
  exact (congrArg (fun z : ℝ => (z : Circle)) (congrFun hv ⟨y,hy⟩)).trans
    (congrFun he ⟨y,hy⟩)

namespace Rays

open Submodule
open scoped RealInnerProductSpace

def patch (e : E3) : Set E3 := {x | 0 < ⟪x,e⟫ ∨ x ∉ ℝ ∙ e}

theorem isOpen (e : E3) : IsOpen (patch e) :=
  (show IsOpen {x | 0 < ⟪x,e⟫} from isOpen_lt continuous_const (by fun_prop)).union
    (ℝ ∙ e).isClosed_of_finiteDimensional.isOpen_compl

theorem star {e : E3} (he : e ≠ 0) : StarConvex ℝ e (patch e) := by
  intro y hy a b ha hb hab
  have hp := real_inner_self_pos.mpr he
  rcases hb.eq_or_lt with h | h
  · have he' : a = 1 := by linarith
    rw [← h,he',one_smul,zero_smul,add_zero]
    exact Or.inl hp
  rcases hy with hy|hy
  · left
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hp.le) (mul_pos h hy)
  · right
    intro hh
    have hm : a • e ∈ ℝ ∙ e := Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    exact hy (((ℝ ∙ e).smul_mem_iff h.ne').mp (by
      simpa only [add_sub_cancel_left] using (ℝ ∙ e).sub_mem hh hm))

theorem neg_span (e : E3) : ℝ ∙ (-e) = ℝ ∙ e := by
  ext x
  rw [mem_span_singleton,mem_span_singleton]
  exact ⟨fun ⟨t,h⟩ => ⟨-t,by simpa using h⟩,fun ⟨t,h⟩ => ⟨-t,by simpa using h⟩⟩

theorem overlap {e : E3} (he : e ≠ 0) : IsConnected (patch e ∩ patch (-e)) := by
  have hs : patch e ∩ patch (-e) = (↑(ℝ ∙ e) : Set E3)ᶜ := by
    ext x
    simp only [patch,mem_inter_iff,mem_ofPred_eq,inner_neg_right,neg_span,
      mem_compl_iff,SetLike.mem_coe]
    refine ⟨fun h hx => ?_,fun h => ⟨Or.inr h,Or.inr h⟩⟩
    linarith [h.1.resolve_right (not_not.mpr hx),h.2.resolve_right (not_not.mpr hx)]
  rw [hs]
  apply isConnected_compl_of_one_lt_codim
  apply one_lt_rank_of_one_lt_finrank
  have hd := (ℝ ∙ e).finrank_quotient_add_finrank
  rw [finrank_span_singleton he,finrank_euclideanSpace_fin] at hd
  omega

theorem cover {e : E3} (he : e ≠ 0) : patch e ∪ patch (-e) = ({0} : Set E3)ᶜ := by
  ext x
  simp only [patch,mem_union,mem_ofPred_eq,inner_neg_right,neg_span,mem_compl_iff,
    mem_singleton_iff]
  constructor
  · rintro h rfl
    simp at h
  intro hx
  by_cases hm : x ∈ ℝ ∙ e
  · obtain ⟨t,rfl⟩ := mem_span_singleton.mp hm
    rw [real_inner_smul_left]
    rcases lt_or_gt_of_ne (show t ≠ 0 from fun h => hx (by rw [h,zero_smul])) with h|h
    · exact Or.inr (Or.inl (neg_pos.mpr (mul_neg_of_neg_of_pos h (real_inner_self_pos.mpr he))))
    · exact Or.inl (Or.inl (mul_pos h (real_inner_self_pos.mpr he)))
  exact Or.inl (Or.inr hm)

theorem punctured {g : E3 → Circle} (hg : ContinuousOn g {0}ᶜ) : RealLift {0}ᶜ g := by
  obtain ⟨e,he⟩ := exists_ne (0:E3)
  have h (v : E3) (hv : v ≠ 0) : RealLift (patch v) g := by
    have := (star hv).contractibleSpace ⟨v,Or.inl (real_inner_self_pos.mpr hv)⟩
    exact RealLift.contractible (isOpen v) (hg.mono (by rw [← cover hv]; exact subset_union_left))
  rw [← cover he]
  exact RealLift.union (isOpen _) (isOpen _) (overlap he) (h e he) (h _ (neg_ne_zero.mpr he))

def clamp (r R : ℝ) (x : E3) := (max r (min ‖x‖ R) / ‖x‖) • x

theorem continuous_clamp (r R : ℝ) : ContinuousOn (clamp r R) {0}ᶜ := by
  unfold clamp
  have h : Continuous (fun x : E3 => max r (min ‖x‖ R)) := by fun_prop
  exact (h.continuousOn.div continuousOn_id.norm (fun _ hx => norm_ne_zero_iff.mpr hx)).smul
    continuousOn_id

theorem clamp_mem {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) {x : E3} (hx : x ≠ 0) :
    ‖clamp r R x‖ ∈ Icc r R := by
  have hp : 0 < max r (min ‖x‖ R) := hr.trans_le (le_max_left _ _)
  rw [clamp,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hp (norm_pos_iff.mpr hx)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  exact ⟨le_max_left _ _,max_le hR (min_le_right _ _)⟩

theorem clamp_eq {r R : ℝ} (hr : 0 < r) {x : E3} (hx : ‖x‖ ∈ Icc r R) :
    clamp r R x = x := by
  rw [clamp,min_eq_left hx.2,max_eq_right hx.1,div_self (hr.trans_le hx.1).ne',one_smul]


end Rays

theorem RealLift.annulus (Φ : E3 ≃ₜ X) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hf : ContinuousOn f A)
    (ha : ∀ x : X, ‖Φ.symm x‖ ∈ Icc r R → x ∈ A) :
    RealLift {x | ‖Φ.symm x‖ ∈ Icc r R} f := by
  have h := hf.comp (Φ.continuous.comp_continuousOn (Rays.continuous_clamp r R))
    (fun x hx => ha _ (by rw [Function.comp_apply,Φ.symm_apply_apply]; exact Rays.clamp_mem hr hR hx))
  obtain ⟨u,hu,he⟩ := Rays.punctured h
  have hs : MapsTo Φ.symm {x | ‖Φ.symm x‖ ∈ Icc r R} {0}ᶜ :=
    fun _ hx => norm_pos_iff.mp (hr.trans_le hx.1)
  refine ⟨u ∘ Φ.symm,hu.comp Φ.symm.continuous.continuousOn hs,fun x hx => ?_⟩
  rw [Function.comp_apply,he _ (hs hx),Function.comp_apply,Function.comp_apply,
    Rays.clamp_eq hr hx,Φ.apply_symm_apply]

end Cut

end StationaryEnds.RiemannianAppendix
