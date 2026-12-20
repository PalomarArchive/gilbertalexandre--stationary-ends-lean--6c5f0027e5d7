module

public import StationaryEnds.VacuumEnd.DipoleShift

/-!
# The radial time section in a fixed analytic chart

The two-form determines a decaying radial section uniquely as a germ.
Its construction starts from any smooth time section, whose coefficients
may grow at infinity. The resulting genuine four-metric realizes both the
dipole shift and the ADM fluxes.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000

open Set MeasureTheory SectionChange

namespace ADM

abbrev TwoForm := E3 →L[ℝ] E3 →L[ℝ] ℝ

noncomputable def timeCurl (α : Shift) (x : E3) : TwoForm :=
  fderiv ℝ α x - (fderiv ℝ α x).flip

theorem timeCurl_apply (α : Shift) (x u v : E3) :
    timeCurl α x u v = fderiv ℝ α x u v - fderiv ℝ α x v u := rfl

variable {α β : Shift} {x : E3}

theorem timeCurl_derivative (h : ContDiffAt ℝ ∞ α x) (u v w : E3) :
    fderiv ℝ (timeCurl α) x u v w =
      fderiv ℝ (fderiv ℝ α) x u v w - fderiv ℝ (fderiv ℝ α) x u w v := by
  let T : TwoForm →L[ℝ] TwoForm :=
    (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((h.fderiv_right top_add_one_le).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (timeCurl α) _ x := hd.sub (T.hasFDerivAt.comp _ hd)
  rw [he.fderiv]
  rfl

theorem timeCurl_closed (h : ContDiffAt ℝ ∞ α x) (u v w : E3) :
    fderiv ℝ (timeCurl α) x u v w + fderiv ℝ (timeCurl α) x v w u +
      fderiv ℝ (timeCurl α) x w u v = 0 := by
  have hs := h.isSymmSndFDerivAt (by simp)
  rw [timeCurl_derivative h,timeCurl_derivative h,timeCurl_derivative h,hs u v,hs v w,hs w u]
  abel

theorem timeCurl_profile (ha : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ α y)
    (h : Scaled 3 (timeCurl α)) :
    ∃ (R K : ℝ) (G : E3 × ℝ → TwoForm), ScaledClosedForm (timeCurl α) G R K ∧
      ContDiffOn ℝ ∞ G (exterior R ×ˢ Icc 0 1) := by
  obtain ⟨K,hK,hb⟩ := h.decays
  have hc := h.smooth
  obtain ⟨r,H,hr,hH,he⟩ := h
  obtain ⟨R,hR,hh⟩ := eventually_iff.mp
    ((eventually_gt r⁻¹).and (ha.and (hb.and hc)))
  let G := fun p : E3 × ℝ => H (p.2,WithLp.ofLp p.1)
  have hmem {y : E3} (hy : y ∈ exterior R) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
      (s,WithLp.ofLp y) ∈ scDom r := by
    change |s| < r * eucR (WithLp.ofLp y)
    rw [abs_of_nonneg hs.1,← norm_eq_eucR_ofLp,mul_comm r]
    exact hs.2.trans_lt ((inv_lt_iff_one_lt_mul₀ hr).mp (hh _ hy).1)
  have hG : ContDiffOn ℝ ∞ G (exterior R ×ˢ Icc 0 1) := by
    intro p hp
    have had := hH.contDiffAt ((isOpen_scDom r).mem_nhds (hmem hp.1 hp.2))
    exact (had.comp p (contDiffAt_snd.prodMk
      (ofLpL.contDiff.contDiffAt.comp p contDiffAt_fst))).contDiffWithinAt
  refine ⟨R,K,G,⟨hR,hK,?_,?_,fun y hy => timeCurl_closed (hh y hy).2.1,
    fun y hy => (hh y hy).2.2.1,hG.of_le (by simp),?_⟩,hG⟩
  · exact fun y hy => ((hh y hy).2.2.2.of_le (by simp)).contDiffWithinAt
  · intro y u v
    rw [timeCurl_apply,timeCurl_apply,neg_sub]
  · intro y hy s hs
    have h' := he s hs.1 _ (hmem hy (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2⟩))
    rw [toLpL_apply,WithLp.toLp_ofLp] at h'
    rw [h',inv_smul_smul₀ (pow_ne_zero _ hs.1.ne')]

theorem compactPrimitive_smooth {R : ℝ} {G : E3 × ℝ → TwoForm}
    (h : ContDiffOn ℝ ∞ G (exterior R ×ˢ Icc 0 1)) :
    ContDiffOn ℝ ∞ (compactPrimitive G) (exterior R) := by
  have hi : ContDiffOn ℝ ∞ (Function.uncurry (fun (y : E3) (s : ℝ) => G (y,s) y))
      (exterior R ×ˢ Icc 0 1) := h.clm_apply contDiffOn_fst
  exact (ContDiffOn.parametric_integral (μ:=volume) (n:=⊤) (isOpen_exterior R)
    isCompact_Icc Ioc_subset_Icc_self hi (by simp)).neg

theorem radial_agreement {R K : ℝ} {G : E3 × ℝ → TwoForm}
    (h : ScaledClosedForm (timeCurl α) G R K)
    (hb : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ β y)
    (he : timeCurl β =ᶠ[infinity] timeCurl α) (hr : ∀ᶠ y in infinity, β y y = 0)
    (hd : Decays 2 β) : β =ᶠ[infinity] compactPrimitive G := by
  obtain ⟨C,_,hc⟩ := hd
  obtain ⟨r,rp,ht⟩ := eventually_iff.mp
    ((eventually_gt R).and (hb.and (he.and (hr.and hc))))
  filter_upwards [eventually_gt r] with y hy
  have hg := h.continuousOn_slice (ht y hy).1
  rw [compactPrimitive,← integral_neg]
  refine radial_primitive (F:=timeCurl α) (K:=C)
    (G:=fun s => -(G (y,s) y)) rp ?_ ?_ ?_ ?_ hy ?_ ?_
  · exact fun z hz => ((ht z hz).2.1.of_le (by simp)).contDiffWithinAt
  · exact fun z hz => (ht z hz).2.2.2.1
  · intro z hz u v
    rw [← (ht z hz).2.2.1,timeCurl_apply]
  · exact fun z hz => (ht z hz).2.2.2.2
  · exact (hg.clm_apply continuousOn_const).neg
  · intro s hs
    rw [h.scale y (ht y hy).1 s ⟨hs.1,hs.2.le⟩,neg_smul]
    rfl

end ADM

namespace Marked

theorem Representative.timeCurl_eq (A : Representative) :
    ADM.timeCurl A.α =ᶠ[ADM.infinity] A.orbit.twist := by
  filter_upwards [ADM.eventually_gt A.R] with x hx
  ext u v
  exact A.primitive _ hx u v

theorem Representative.timeCurl_scaled (A : Representative) :
    ADM.Scaled 3 (ADM.timeCurl A.α) := by
  obtain ⟨D,hm,hj⟩ := A.orbit.construction
  obtain ⟨s,_,ht⟩ := Orbit.physical_of_moments hm hj
  obtain ⟨r,hr,hr',hnear⟩ := exists_radius D.U
  have hd := compactData_U D.small hr hr' hnear
  have h0 := D.current_zero.mp (by rw [hj]; exact A.current_zero)
  have hs : ADM.Scaled 3 D.orbit.twist :=
    ⟨_,_,mul_pos D.pos hr,ADM.spinProfile_smooth D.pos hd,ADM.spinProfile_scale D.pos hd h0⟩
  apply hs.congr
  filter_upwards [ADM.eventually_gt s,A.timeCurl_eq] with x hx he
  rw [he]
  rw [norm_eq_eucR_ofLp] at hx
  exact (ht _ hx).2.2.2

theorem Representative.timeCurl_profile (A : Representative) :
    ∃ (R K : ℝ) (G : E3 × ℝ → ADM.TwoForm),
      ScaledClosedForm (ADM.timeCurl A.α) G R K ∧
      ContDiffOn ℝ ∞ G (exterior R ×ˢ Icc 0 1) := by
  apply ADM.timeCurl_profile _ A.timeCurl_scaled
  filter_upwards [ADM.eventually_gt A.R] with y hy
  exact A.smooth.contDiffAt ((isOpen_exterior _).mem_nhds hy)

/-- The normalization fixes the lapse, twist and orbit metric pointwise.
Only the time section is changed, over the same exterior coordinates. -/
theorem Representative.radial_section (A : Representative) :
    ∃ B : Representative, B.orbit = A.orbit ∧ B.Equivalent A ∧
      (∀ y ∈ exterior B.R, B.α y y = 0) ∧ ADM.Scaled 2 B.α ∧
      ADM.Falloff 3 (fun y => B.α y - ADM.dipoleShift (A.moments.2 1) y) ∧
      ADM.IntegrableCharges (A.moments.1 0 Fin.elim0) B.metric := by
  obtain ⟨R,K,G,h,hG⟩ := A.timeCurl_profile
  have sub : exterior (max R A.R) ⊆ exterior (E:=E3) R :=
    fun y hy => (le_max_left R A.R).trans_lt (show max R A.R < ‖y‖ from hy)
  let B : Representative :=
    ⟨A.orbit,compactPrimitive G,max R A.R,h.pos.trans_le (le_max_left _ _),
      (ADM.compactPrimitive_smooth hG).mono sub,fun y hy u v =>
        (h.compactPrimitive_d (sub hy) u v).trans
          (A.primitive y ((le_max_right R A.R).trans_lt (show max R A.R < ‖y‖ from hy)) u v)⟩
  have hg (y) (hy : y ∈ exterior B.R) : B.α y y = 0 := h.compactPrimitive_self (sub hy)
  have hd : ADM.Decays 2 B.α :=
    ⟨K,h.knn,(ADM.eventually_gt B.R).mono fun _ hy => h.norm_compactPrimitive_le (sub hy)⟩
  exact ⟨B,rfl,Representative.of_moments rfl,hg,B.radial_falloff ((ADM.eventually_gt B.R).mono hg) hd⟩

/-- Uniqueness of the radial section for fixed marked data, as equality
of shifts on an entire exterior region. -/
theorem Representative.radial_unique {A B : Representative}
    (hm : A.moments = B.moments)
    (hg : ∀ᶠ y in ADM.infinity, A.α y y = 0) (ha : ADM.Decays 2 A.α)
    (hg' : ∀ᶠ y in ADM.infinity, B.α y y = 0) (hb : ADM.Decays 2 B.α) :
    A.α =ᶠ[ADM.infinity] B.α := by
  obtain ⟨R,K,G,h,_⟩ := A.timeCurl_profile
  obtain ⟨s,_,ht⟩ := Orbit.physical_of_moments (P:=B.orbit) (Q:=A.orbit)
    (congrArg Prod.fst hm.symm) (congrArg Prod.snd hm.symm)
  have he : ADM.timeCurl B.α =ᶠ[ADM.infinity] ADM.timeCurl A.α := by
    filter_upwards [B.timeCurl_eq,A.timeCurl_eq,ADM.eventually_gt s] with y hy hy' hs
    rw [hy,hy']
    rw [norm_eq_eucR_ofLp] at hs
    exact (ht _ hs).2.2.2
  have hs := (A.radial_falloff hg ha).1.smooth
  have hs' := (B.radial_falloff hg' hb).1.smooth
  exact (ADM.radial_agreement h hs EventuallyEq.rfl hg ha).trans
    (ADM.radial_agreement h hs' he hg' hb).symm

end Marked

end StationaryEnds
