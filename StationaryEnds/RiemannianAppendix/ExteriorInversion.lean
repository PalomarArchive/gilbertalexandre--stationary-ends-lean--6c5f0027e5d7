module

public import StationaryEnds.RiemannianAppendix.AnnularDifferential

/-!
# Global inversion on an exterior

On a full exterior a smooth local diffeomorphism that is radially accurate
has no additional sheets once one sufficiently large value has exactly one
preimage. This uses compactness and connectedness of the target exterior.
It does not assume that the preimage of the exterior is connected.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace RegularAt

variable {f : E3 → E3} {x : E3} (h : RegularAt f x)
include h

theorem isomorphism : ∃ L : E3 ≃L[ℝ] E3, HasFDerivAt f (L : E3 →L[ℝ] E3) x := by
  let L := LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap h.2
  exact ⟨L.toContinuousLinearEquiv, (h.1.differentiableAt (by simp)).hasFDerivAt⟩

theorem local_equiv : ∃ e : OpenPartialHomeomorph E3 E3, x ∈ e.source ∧ ⇑e = f := by
  obtain ⟨L,hL⟩ := h.isomorphism
  exact ⟨h.1.toOpenPartialHomeomorph f hL (by simp),
    h.1.mem_toOpenPartialHomeomorph_source hL (by simp), rfl⟩

theorem image_mem {U : Set E3} (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  obtain ⟨e,he,rfl⟩ := h.local_equiv
  exact e.image_mem_nhds he hU

end RegularAt

/-- The radius is a proper exhaustion. Only points on or beyond the
inner boundary are required to be regular. -/
structure RegularExterior (r : E3 → ℝ) (f : E3 → E3) (R : ℝ) : Prop where
  pos : 0 < R
  continuous_r : Continuous r
  proper_r : Tendsto r (cocompact E3) atTop
  regular : ∀ x, R ≤ r x → RegularAt f x
  radial : ∀ x, R ≤ r x → |‖f x‖ - r x| ≤ (1 / 100) * r x

namespace RegularExterior

variable {r : E3 → ℝ} {f : E3 → E3} {R : ℝ} (h : RegularExterior r f R)
include h

theorem compact_slice (D : ℝ) : IsCompact {x | R ≤ r x ∧ r x ≤ D} := by
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp (h.proper_r (Ioi_mem_atTop D))
  refine hK.of_isClosed_subset (isClosed_Icc.preimage h.continuous_r) ?_
  intro x hx
  exact by_contra fun hx' => hx.2.not_gt (hout hx')

/-- Preimages of nearby points stay in any open neighborhood of a
given fiber, including when the fiber is empty. -/
theorem no_extra {y : E3} (hy : 2 * R < ‖y‖) {U : Set E3} (hU : IsOpen U)
    (hpre : ∀ x, R < r x → f x = y → x ∈ U) :
    ∀ᶠ z in 𝓝 y, ∀ x, R < r x → f x = z → x ∈ U := by
  let K := {x | R ≤ r x ∧ r x ≤ 2 * (‖y‖ + 1)} \ U
  have hc : IsCompact (f '' K) :=
    ((h.compact_slice _).diff hU).image_of_continuousOn
      (fun x hx => (h.regular x hx.1.1).1.continuousAt.continuousWithinAt)
  have hyK : y ∈ (f '' K)ᶜ := by
    rintro ⟨x,hx,he⟩
    have hr := (abs_le.mp (h.radial x hx.1.1)).2
    rw [he] at hr
    exact hx.2 (hpre x (by linarith [h.pos]) he)
  have hny := continuous_norm.continuousAt (gt_mem_nhds (by linarith : ‖y‖ < ‖y‖ + 1))
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hyK,hny] with z hz hz'
  intro x hx he
  have hr := (abs_le.mp (h.radial x hx.le)).1
  rw [he] at hr
  change ‖z‖ < ‖y‖ + 1 at hz'
  by_contra hun
  exact hz ⟨x,⟨⟨hx.le,by linarith [h.pos]⟩,hun⟩,he⟩

theorem unique_open : IsOpen {y | 2 * R < ‖y‖ ∧ ∃! x, R < r x ∧ f x = y} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hy,x,⟨hx,rfl⟩,hu⟩
  obtain ⟨e,he,hef⟩ := (h.regular x hx.le).local_equiv
  have hU := h.no_extra hy e.open_source (fun z hz hez => (hu _ ⟨hz,hez⟩).symm ▸ he)
  have hV := (h.regular x hx.le).image_mem (h.continuous_r.continuousAt (lt_mem_nhds hx))
  filter_upwards [continuous_norm.continuousAt (lt_mem_nhds hy),hU,hV]
    with z hz hz' hz''
  obtain ⟨u,hu',hu''⟩ := hz''
  refine ⟨hz,u,⟨hu',hu''⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  exact e.injOn (hz' _ hv hv') (hz' _ hu' hu'') (by rw [hef,hv',hu''])

theorem multiple_open : IsOpen {y | 2 * R < ‖y‖ ∧ ¬∃! x, R < r x ∧ f x = y} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hy,hn⟩
  have hy' := continuous_norm.continuousAt (lt_mem_nhds hy)
  by_cases hex : ∃ x, R < r x ∧ f x = y
  · obtain ⟨x,hx,hfx⟩ := hex
    have hn' : ¬∀ z, R < r z ∧ f z = y → z = x := fun ht => hn ⟨x,⟨hx,hfx⟩,ht⟩
    push Not at hn'
    obtain ⟨u,⟨hu,hfu⟩,hux⟩ := hn'
    obtain ⟨U,V,hU,hV,huU,hxV,hdis⟩ := t2_separation hux
    have h1 := (h.regular u hu.le).image_mem
      (inter_mem (hU.mem_nhds huU) (h.continuous_r.continuousAt (lt_mem_nhds hu)))
    have h2 := (h.regular x hx.le).image_mem
      (inter_mem (hV.mem_nhds hxV) (h.continuous_r.continuousAt (lt_mem_nhds hx)))
    rw [hfu] at h1
    rw [hfx] at h2
    filter_upwards [hy',h1,h2] with z hz h1' h2'
    obtain ⟨p,⟨hp,hp'⟩,hp''⟩ := h1'
    obtain ⟨q,⟨hq,hq'⟩,hq''⟩ := h2'
    refine ⟨hz,fun huniq => ?_⟩
    have he : p = q := huniq.unique ⟨hp',hp''⟩ ⟨hq',hq''⟩
    exact Set.disjoint_left.mp hdis hp (he.symm ▸ hq)
  · have he := h.no_extra hy isOpen_empty (fun x hx hf => (hex ⟨x,hx,hf⟩).elim)
    filter_upwards [hy',he] with z hz hz'
    exact ⟨hz,fun ⟨x,⟨hx,hf⟩,_⟩ => hz' x hx hf⟩

/-- The target exterior is connected. The number of preimages being
one is both open and closed there. -/
theorem unique_on_exterior {y₀ : E3} (h₀ : 2 * R < ‖y₀‖)
    (hu : ∃! x, R < r x ∧ f x = y₀) (y : E3) (hy : 2 * R < ‖y‖) :
    ∃! x, R < r x ∧ f x = y := by
  let Y := {z : E3 | ‖z‖ ∈ Ioi (2 * R)}
  have hc : IsPreconnected Y :=
    preconnected_norm_shell isPreconnected_Ioi (Ioi_subset_Ioi (by linarith [h.pos]))
  by_contra hn
  have hcover : Y ⊆ {z | 2 * R < ‖z‖ ∧ ∃! x, R < r x ∧ f x = z} ∪
      {z | 2 * R < ‖z‖ ∧ ¬∃! x, R < r x ∧ f x = z} := by
    intro z hz
    rcases em (∃! x, R < r x ∧ f x = z) with hyes | hno
    · exact Or.inl ⟨hz,hyes⟩
    · exact Or.inr ⟨hz,hno⟩
  obtain ⟨z,_,h1,h2⟩ := hc _ _ h.unique_open h.multiple_open hcover
    ⟨y₀,h₀,h₀,hu⟩ ⟨y,hy,hy,hn⟩
  exact h2.2 h1.2

/-- Restrict the physical region to the inverse image of the target
exterior and obtain an open partial homeomorphism with smooth inverse. -/
theorem invert {y₀ : E3} (h₀ : 2 * R < ‖y₀‖) (hu : ∃! x, R < r x ∧ f x = y₀) :
    ∃ e : OpenPartialHomeomorph E3 E3, ⇑e = f ∧
      e.source = {x | R < r x ∧ 2 * R < ‖f x‖} ∧ e.target = {y | 2 * R < ‖y‖} ∧
      (∀ x ∈ e.source, ContDiffAt ℝ ∞ e x) ∧ (∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y) := by
  let X := {x | R < r x ∧ 2 * R < ‖f x‖}
  let Y := {y : E3 | 2 * R < ‖y‖}
  have ho : IsOpen X := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,hx'⟩
    filter_upwards [h.continuous_r.continuousAt (lt_mem_nhds hx),
      (h.regular x hx.le).1.continuousAt.norm (lt_mem_nhds hx')] with y hy hy'
    exact ⟨hy,hy'⟩
  have ht : IsOpen Y := isOpen_lt continuous_const continuous_norm
  have hb : BijOn f X Y := by
    refine ⟨fun _ hx => hx.2, ?_, ?_⟩
    · intro x hx z hz he
      exact (h.unique_on_exterior h₀ hu _ hx.2).unique ⟨hx.1,rfl⟩ ⟨hz.1,he.symm⟩
    · intro y hy
      obtain ⟨x,⟨hx,hfx⟩,_⟩ := h.unique_on_exterior h₀ hu _ hy
      exact ⟨x,⟨hx,by rw [hfx]; exact hy⟩,hfx⟩
  have hc : ContinuousOn f X := fun x hx => (h.regular x hx.1.le).1.continuousAt.continuousWithinAt
  have hi : ContinuousOn (Function.invFunOn f X) Y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
    apply ContinuousAt.continuousWithinAt
    intro U hU
    rw [hb.invOn_invFunOn.1 hx] at hU
    change Function.invFunOn f X ⁻¹' U ∈ 𝓝 (f x)
    filter_upwards [(h.regular x hx.1.le).image_mem (inter_mem (ho.mem_nhds hx) hU)] with z hz
    obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hz
    rw [mem_preimage, hb.invOn_invFunOn.1 hw]
    exact hw'
  let e : OpenPartialHomeomorph E3 E3 :=
    { toPartialEquiv := hb.toPartialEquiv f X Y
      open_source := ho
      open_target := ht
      continuousOn_toFun := hc
      continuousOn_invFun := hi }
  refine ⟨e,rfl,rfl,rfl,fun x hx => (h.regular x (show x ∈ X from hx).1.le).1,?_⟩
  intro y hy
  have hx : e.symm y ∈ X := e.map_target hy
  have hr := h.regular (e.symm y) hx.1.le
  obtain ⟨L,hL⟩ := hr.isomorphism
  exact e.contDiffAt_symm hy hL hr.1


end RegularExterior


namespace AlignedChain

variable {g : E3 → Bil3} (B : AlignedChain g)

/-- Pick a point in a gap where the interpolation is exactly a chart.
Radial accuracy traps *all* its preimages in that same gap. -/
theorem single_value {R : ℝ} (h : RegularExterior B.A.r B.atlas.glued R) :
    ∃ y : E3, 2 * R < ‖y‖ ∧ ∃! x, R < B.A.r x ∧ B.atlas.glued x = y := by
  obtain ⟨j,hj⟩ := (B.A.S_tendsto.eventually (eventually_gt_atTop (2 * R))).exists
  let u : E3 := EuclideanSpace.single 0 (7/5)
  have hu : ‖u‖ = 7 / 5 := by simp [u]
  have hs := (B.A.e j).source u (by linarith) (by linarith)
  let x := (B.A.e j).F u
  have hx : x ∈ B.atlas.W j := (B.A.e j).F.map_source hs
  have hz : ‖B.atlas.z j x‖ = 7 / 5 := by
    change ‖B.z j ((B.A.e j).F u)‖ = _
    rw [B.norm_z,(B.A.e j).F.left_inv hs,hu]
  have hp := B.A.S_pos j
  have hr : |7 / 5 - B.A.r x / B.A.S j| ≤ 1 / 1000 := by
    have hv := (B.atlas.radial _ _ hx).trans (B.A.small j)
    rw [hz] at hv
    exact hv
  obtain ⟨h1,h2⟩ := abs_le.mp hr
  have hxR : R < B.A.r x := by
    have hv : 1 ≤ B.A.r x / B.A.S j := by linarith
    rw [le_div_iff₀ hp] at hv
    linarith [h.pos]
  have hε : ∀ k, B.atlas.ε k ≤ 1/8 := fun k => (B.A.small k).trans (by norm_num)
  have hg := B.atlas.gap (j := j) (x := x) hε
    (show 19/16 ≤ B.A.r x / B.A.S j by linarith)
    (show B.A.r x / B.A.S j ≤ 13/8 by linarith)
  have hn : ‖B.atlas.glued x‖ = B.A.S j * (7 / 5) := by
    rw [hg, norm_smul, Real.norm_of_nonneg (B.atlas.S_pos j).le, hz]
    rfl
  refine ⟨B.atlas.glued x,by linarith, x,⟨hxR,rfl⟩,?_⟩
  rintro z ⟨hzR,he⟩
  have hrad := h.radial z hzR.le
  rw [he,hn] at hrad
  obtain ⟨hl,hu'⟩ := abs_le.mp hrad
  have hlow : 19/16 ≤ B.A.r z / B.A.S j := (le_div_iff₀ hp).mpr (by linarith [h.pos])
  have hhigh : B.A.r z / B.A.S j ≤ 13/8 := (div_le_iff₀ hp).mpr (by linarith [h.pos])
  have hW : z ∈ B.atlas.W j := (B.bands j z (by linarith) (by linarith)).1
  rw [B.atlas.gap (j := j) (x := z) hε hlow hhigh,hg] at he
  apply B.atlas.injOn j hW hx
  have hinv := congrArg ((B.atlas.S j)⁻¹ • ·) he
  rwa [inv_smul_smul₀ (B.atlas.S_pos j).ne',inv_smul_smul₀ (B.atlas.S_pos j).ne'] at hinv

end AlignedChain

end StationaryEnds.RiemannianAppendix
