module

public import StationaryEnds.RiemannianAppendix.FlatAtlasCover
public import StationaryEnds.RiemannianAppendix.PuncturedLift

/-!
# Lifting on the Euclidean annulus

The model annulus is a radial image of punctured three-space with a
continuous right inverse. Lift this radial map on two star-shaped
patches. They have connected intersection, so one common starting
value makes the two lifts agree there.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace Radial

def inward (t : ℝ) := (20*t + 1)/(10+t)

def outward (t : ℝ) := (10*t - 1)/(20-t)

theorem inward_mem {t : ℝ} (ht : 0 < t) : inward t ∈ band := by
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < 10+t)).mpr
    linarith
  apply (div_lt_iff₀ (by positivity : 0 < 10+t)).mpr
  linarith

theorem outward_pos {t : ℝ} (ht : t ∈ band) : 0 < outward t :=
  div_pos (by linarith [ht.1]) (sub_pos.mpr ht.2)

theorem left {t : ℝ} (ht : t ∈ band) : inward (outward t) = t := by
  apply (div_eq_iff (show 10 + outward t ≠ 0 by have := outward_pos ht; positivity)).mpr
  have hh : outward t * (20-t) = 10*t - 1 := div_mul_cancel₀ _ (sub_pos.mpr ht.2).ne'
  linarith

def shrink (x : E3) := (inward ‖x‖/‖x‖) • x

def expand (x : E3) := (outward ‖x‖/‖x‖) • x

theorem shrink_cont : ContinuousOn shrink {0}ᶜ := by
  have hc : Continuous (fun x : E3 => inward ‖x‖) := by
    unfold inward
    fun_prop (disch := intro; positivity)
  exact (hc.continuousOn.div continuousOn_id.norm (fun _ hx => norm_ne_zero_iff.mpr hx)).smul
    continuousOn_id

theorem expand_cont : ContinuousOn expand model := by
  have hc : ContinuousOn (fun x : E3 => outward ‖x‖) model :=
    (show ContinuousOn (fun x : E3 => 10*‖x‖ - 1) model by fun_prop).div
      (by fun_prop) (fun x hx => (sub_pos.mpr hx.2).ne')
  exact (hc.div continuousOn_id.norm (fun _ hx => (band_pos hx).ne')).smul continuousOn_id

theorem shrink_mem {x : E3} (hx : x ≠ 0) : shrink x ∈ model := by
  have hp := norm_pos_iff.mpr hx
  change ‖shrink x‖ ∈ band
  rw [shrink,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (band_pos (inward_mem hp)) hp),
    div_mul_cancel₀ _ hp.ne']
  exact inward_mem hp

theorem norm_expand {x : E3} (hx : x ∈ model) : ‖expand x‖ = outward ‖x‖ := by
  have hp := band_pos hx
  rw [expand,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (outward_pos hx) hp),
    div_mul_cancel₀ _ hp.ne']

theorem expand_ne {x : E3} (hx : x ∈ model) : expand x ≠ 0 := by
  rw [← norm_pos_iff,norm_expand hx]
  exact outward_pos hx

theorem shrink_expand {x : E3} (hx : x ∈ model) : shrink (expand x) = x := by
  rw [shrink,norm_expand hx,left hx,expand,smul_smul,div_mul_div_cancel₀ (outward_pos hx).ne',
    div_self (band_pos hx).ne',one_smul]

theorem connected : IsConnected model := by
  have hr : 1 < Module.rank ℝ E3 := Module.one_lt_rank_of_one_lt_finrank (by
    rw [finrank_euclideanSpace,Fintype.card_fin]; norm_num)
  have he : shrink '' ({0} : Set E3)ᶜ = model := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hx => shrink_mem hx)
      (fun x hx => ⟨expand x,expand_ne hx,shrink_expand hx⟩)
  rw [←he]
  exact (isConnected_compl_singleton_of_one_lt_rank hr (0:E3)).image _ shrink_cont

open Cut.Rays

variable {Y : Type} [TopologicalSpace Y] {π : Y → E3} {y₀ : Y} {U : Set E3}

theorem patch_lift (h : IsCoveringMapOn π model)
    {e : E3} (he : e ≠ 0) {x : E3} (hx : x ∈ patch e) (h₀ : π y₀ = shrink x) :
    ∃ F : E3 → Y, ContinuousOn F (patch e) ∧ F x = y₀ ∧
      ∀ y ∈ patch e, π (F y) = shrink y := by
  classical
  have hn : patch e ⊆ ({0}:Set E3)ᶜ := by rw [←cover he]; exact subset_union_left
  have := (star he).contractibleSpace ⟨e,Or.inl (real_inner_self_pos.mpr he)⟩
  have := (Cut.Rays.isOpen e).locallyPathConnectedSpace
  let g : C(patch e,E3) := ⟨_,(shrink_cont.mono hn).domRestrict⟩
  obtain ⟨L,⟨hl,heq⟩,_⟩ := h.existsUnique_continuousMap_lifts g (a₀ := ⟨x,hx⟩) h₀
    (fun y => shrink_mem (hn y.property))
  let F := fun z => if hz : z ∈ patch e then L ⟨z,hz⟩ else y₀
  have hF : (patch e).domRestrict F = L := funext (fun z => by simp [F])
  refine ⟨F,continuousOn_iff_continuous_domRestrict.mpr (hF.symm ▸ L.continuous),
    by simp [F,hx,hl],fun y hy => ?_⟩
  exact (congrArg π (congrFun hF ⟨y,hy⟩)).trans (congrFun heq ⟨y,hy⟩)

theorem common_lift (h : IsCoveringMapOn π model) (hU : IsConnected U)
    (hn : U ⊆ ({0}:Set E3)ᶜ) {F G : E3 → Y} (hf : ContinuousOn F U) (hg : ContinuousOn G U)
    (he : ∀ y ∈ U, π (F y) = shrink y) (he' : ∀ y ∈ U, π (G y) = shrink y)
    {x : E3} (hx : x ∈ U) (hx' : F x = G x) : EqOn F G U := by
  let f := fun z : U => (⟨F z,by
    rw [mem_preimage,he _ z.property]
    exact shrink_mem (hn z.property)⟩ : π ⁻¹' model)
  let g := fun z : U => (⟨G z,by
    rw [mem_preimage,he' _ z.property]
    exact shrink_mem (hn z.property)⟩ : π ⁻¹' model)
  have hc : Continuous f := hf.domRestrict.subtype_mk _
  have hc' : Continuous g := hg.domRestrict.subtype_mk _
  have heq : model.restrictPreimage π ∘ f = model.restrictPreimage π ∘ g :=
    funext fun z => Subtype.ext ((he z z.2).trans (he' z z.2).symm)
  have := isPreconnected_iff_preconnectedSpace.mp hU.isPreconnected
  have hh := (h.isCoveringMap_restrictPreimage model).eq_of_comp_eq hc hc' heq ⟨x,hx⟩
    (Subtype.ext hx')
  exact fun y hy => congrArg Subtype.val (congrFun hh ⟨y,hy⟩)

theorem lift_annulus (h : IsCoveringMapOn π model) (h₀ : π y₀ ∈ model) :
    ∃ F : E3 → Y, ContinuousOn F model ∧ F (π y₀) = y₀ ∧ ∀ y ∈ model, π (F y) = y := by
  classical
  let x := expand (π y₀)
  have hx : x ≠ 0 := expand_ne h₀
  have hx' : x ∈ patch x := Or.inl (real_inner_self_pos.mpr hx)
  obtain ⟨F,hF,hFx,hf⟩ := patch_lift h hx hx' (shrink_expand h₀).symm
  have hu := overlap hx
  obtain ⟨b,hb⟩ := hu.nonempty
  obtain ⟨G,hG,hGb,hg⟩ := patch_lift h (neg_ne_zero.mpr hx) hb.2 (hf b hb.1)
  have he : EqOn F G (patch x ∩ patch (-x)) :=
    common_lift h hu (by rw [←cover hx]; exact inter_subset_left.trans subset_union_left)
      (hF.mono inter_subset_left) (hG.mono inter_subset_right)
      (fun _ hz => hf _ hz.1) (fun _ hz => hg _ hz.2) hb hGb.symm
  let L := (patch x).piecewise F G
  have hl : EqOn L F (patch x) := (patch x).piecewise_eqOn F G
  have hr : EqOn L G (patch (-x)) := by
    intro y hy
    by_cases hy' : y ∈ patch x
    · exact (hl hy').trans (he ⟨hy',hy⟩)
    exact (patch x).piecewise_eqOn_compl F G hy'
  have hc : ContinuousOn L ({0}:Set E3)ᶜ := by
    rw [← cover hx]
    exact (hF.congr hl).union_of_isOpen (hG.congr hr) (Cut.Rays.isOpen _) (Cut.Rays.isOpen _)
  refine ⟨L ∘ expand,hc.comp expand_cont (fun _ hy => expand_ne hy),(hl hx').trans hFx,?_⟩
  intro y hy
  have hm : expand y ∈ patch x ∪ patch (-x) := by rw [cover hx]; exact expand_ne hy
  rw [Function.comp_apply]
  rcases hm with hm|hm
  · rw [hl hm,hf _ hm,shrink_expand hy]
  rw [hr hm,hg _ hm,shrink_expand hy]

end Radial

end StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas
