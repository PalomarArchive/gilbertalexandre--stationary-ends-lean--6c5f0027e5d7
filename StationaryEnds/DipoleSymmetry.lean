module

public import StationaryEnds.UnmarkedQuotient
public import StationaryEnds.Theorem1Complete

/-!
# Nonparallel mass and current dipoles

The two leading vectors fix an oriented spatial frame. The orientation
and time orientation of any local self-isometry therefore force the
spatial map to be the identity as a germ. Linear independence excludes
a rotated static pair in any isometric analytic completion.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Dipole

open Set Filter Topology XSpace
open scoped ContDiff


open Matrix CoordinateHansen Full4D Punctured Eikonal SectionChange Marked
open scoped Matrix

variable {R : Eikonal.Mat} {v w : Point} {A B : Punctured.Compact} {Φ Ψ : Transform}

/-- A matrix fixing two independent covectors also fixes their
oriented normal, and hence the entire frame. -/
theorem trivial_stabilizer (h : v ⨯₃ w ≠ 0) (ho : Rᵀ * R = 1) (hd : R.det = 1)
    (hv : Rᵀ *ᵥ v = v) (hw : Rᵀ *ᵥ w = w) : R = 1 := by
  rw [mulVec_transpose] at hv hw
  have h₁ (x : Point) : (x ᵥ* R) ⬝ᵥ (v ⨯₃ w) = x ⬝ᵥ (v ⨯₃ w) := by
    let X : Eikonal.Mat := ![x,v,w]
    have hM : ![x ᵥ* R, v, w] = X * R := by
      ext i j
      fin_cases i
      · rfl
      · exact (congrFun hv j).symm
      · exact (congrFun hw j).symm
    rw [triple_product_eq_det,triple_product_eq_det,hM,det_mul,hd,mul_one]

  have h₂ : R *ᵥ (v ⨯₃ w) = v ⨯₃ w := by
    funext i
    simpa only [← dotProduct_mulVec, single_dotProduct,one_mul] using
      h₁ (Pi.single i 1)
  have h₃ : (v ⨯₃ w) ᵥ* R = v ⨯₃ w := by
    have h₄ := congrArg (Rᵀ *ᵥ ·) h₂
    rwa [mulVec_mulVec,ho,one_mulVec,mulVec_transpose,eq_comm] at h₄
  let M : Eikonal.Mat := ![v ⨯₃ w,v,w]
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero,show M.det = _ from (triple_product_eq_det _ _ _).symm]
    exact mt dotProduct_self_eq_zero.mp h
  have hf : M * R = M := by
    ext i j
    fin_cases i
    · exact congrFun h₃ j
    · exact congrFun hv j
    · exact congrFun hw j
  calc R = (M⁻¹ * M) * R := by rw [nonsing_inv_mul M hM,one_mul]
    _ = 1 := by rw [Matrix.mul_assoc,hf,nonsing_inv_mul M hM]

abbrev seq (v : Point) : Moments := dipoleSeq (WithLp.toLp 2 v)

def data (v w : Point) : ListPair := (seq v,seq w)

lemma admissible (v w : Point) : Admissible (data v w) :=
  ⟨dipoleSeq_mem_stf _,dipoleSeq_mem_stf _,factorialClass_dipoleSeq _,
    factorialClass_dipoleSeq _,rfl⟩

lemma first (h : v ⨯₃ w ≠ 0) : First (data v w) 1 := by
  refine ⟨Or.inl (vecToTensor1_ne_zero ?_),?_⟩
  · intro he
    have hz : v = 0 := congrArg WithLp.ofLp he
    exact h (by rw [hz,map_zero,LinearMap.zero_apply])
  intro k hk
  obtain rfl : k = 0 := by omega
  exact ⟨rfl,rfl⟩

lemma centered (h : v ⨯₃ w ≠ 0) : Centered (data v w) := by
  intro n hn
  rw [first_unique hn (first h)]
  intro i
  simp [shiftedNext,castS,data,seq,dipoleSeq,castT]

def grad (F : Point → ℝ) : Point := fun i => pd i F 0

lemma dipole {f : Point → ℝ} {g gi : Point → Eikonal.Mat} :
    ghMoment g gi f 1 = vecToTensor1 (WithLp.toLp 2 (grad f)) := by
  rw [ghMoment,stfProj_of_mem (mem_stf_one _),ghTensor_one]
  ext i
  simp [atZero,covDeriv,vecToTensor1,grad]

lemma vector_dipole {u : Point} (he : seq v 1 = rot R (vecToTensor1 (WithLp.toLp 2 u))) :
    v = R *ᵥ u := by
  rw [rot_vecToTensor1] at he
  exact funext fun i => congrArg (fun T : Tensor 1 => T (fun _ => i)) he

lemma vector_smul {u : Point} {c : ℝ}
    (he : seq v 1 = c • rot R (vecToTensor1 (WithLp.toLp 2 u))) :
    v = c • (R *ᵥ u) := by
  rw [rot_vecToTensor1] at he
  exact funext fun i => congrArg (fun T : Tensor 1 => T (fun _ => i)) he

lemma frame_identity (h : v ⨯₃ w ≠ 0) (hm : A.moments = data v w)
    (T : Link innerEnd innerEnd A.metric A.metric Φ Ψ) (ho : Oriented innerEnd Φ) :
    frame Φ = 1 := by
  have hc : Centered A.moments := hm.symm ▸ centered h
  have he := T.centered_action hc hc
  rw [hm] at he
  have hd := T.oriented_iff.mp ho
  refine trivial_stabilizer h T.orthogonal hd ?_ ?_
  · exact (vector_dipole (congrArg (fun m : ListPair => m.1 1) he)).symm
  have hj := congrArg (fun m : ListPair => m.2 1) he
  change seq w 1 = (1 * (frame Φ).det) • rot (frame Φ)ᵀ (seq w 1) at hj
  rw [hd,one_mul,one_smul] at hj
  exact (vector_dipole hj).symm

lemma marked (h : v ⨯₃ w ≠ 0) (hm : A.moments = data v w)
    (T : Link innerEnd innerEnd A.metric A.metric Φ Ψ) (ho : Oriented innerEnd Φ) :
    Preserves A A Φ := by
  have hc : Centered A.moments := by rw [hm]; exact centered h
  have hn : A.moments ≠ 0 := by rw [hm]; exact (first h).nonzero
  obtain ⟨σ,hσ,hd,hg,he⟩ := T.bare.centered_origin hn hc hc
  obtain ⟨_,_,hs,_⟩ := T.extension
  refine ⟨frame_derivative (hs.regular.differentiableAt (by simp)) (frame_identity h hm T ho),
    σ,hσ,?_,he⟩
  have hh : fderiv ℝ σ 0 = 0 := by
    ext x
    simp [fderiv_apply_eq_sum_pd,hg]
  rw [← hh]
  exact hd.hasFDerivAt

lemma marked_spatial_identity (T : Link innerEnd innerEnd A.metric A.metric Φ Ψ)
    (hp : Preserves A A Φ) : pointed Φ =ᶠ[𝓝 0] id := by
  obtain ⟨D⟩ := A.radialize 0
  have V := D.link.compose (T.compose (D.link.reverse outer_stable inner_stable))
  let Υ := (rise kelvin ∘ rise D.L) ∘ Φ ∘ rise D.F ∘ rise kelvin
  have he : Marked.project Υ =ᶠ[ADM.infinity] id :=
    marked_projection V.radial (conjugate_marked D D T hp)
  have hu : project3 Υ =ᶠ[beyond] id := by
    filter_upwards [toLp_beyond.eventually he] with y hy
    exact congrArg ofLpL hy
  have ht := D.normal.change
  have hF := ht.symm.punctured
  have he' : D.F ∘ D.L =ᶠ[puncture] id := ht.right.filter_mono nhdsWithin_le_nhds
  refine Comparison.fill_eq ?_ (pointed_zero Φ)
  filter_upwards [he',pointed_eq Φ,hF.eventually (kelvin_out.eventually hu),
    hF.eventually puncture_nonzero,T.pointed_tends.eventually (hF.eventually puncture_nonzero),
    T.pointed_tends.eventually he'] with x hx hφ hk hL hL' hx'
  change D.F (D.L x) = x at hx
  change D.F (D.L (pointed Φ x)) = pointed Φ x at hx'
  change project3 ((rise kelvin ∘ rise D.L) ∘ Φ ∘ rise D.F ∘ rise kelvin)
    (kelvin (D.L x)) = kelvin (D.L x) at hk
  rw [strip_spatial,kelvin_twice hL,hx,← hφ] at hk
  have h := congrArg (D.F ∘ kelvin) hk
  simp only [Function.comp_apply,kelvin_twice hL,kelvin_twice hL',hx',hx] at h
  exact h

/-- Every oriented time-oriented self-isometry of the spacetime
germ fixes each spatial orbit, with no prior condition on its frame,
origin or action on the stationary field. -/
theorem spatial_identity (h : v ⨯₃ w ≠ 0) (hm : A.moments = data v w)
    (T : Bare innerEnd innerEnd A.metric A.metric Φ Ψ)
    (ho : Oriented innerEnd Φ) (hf : Future innerEnd A.metric Φ) :
    ∀ᶠ p in innerEnd, spat (Φ p) = spat p := by
  have hn : A.moments ≠ 0 := by rw [hm]; exact (first h).nonzero
  have U := T.future_link hn hf
  have he := marked_spatial_identity U (marked h hm U ho)
  have hs : Tendsto spat innerEnd (𝓝 0) :=
    (tendsto_comap : Tendsto spat innerEnd puncture).mono_right nhdsWithin_le_nhds
  filter_upwards [U.project_pointed,hs.eventually he] with p hp hx
  exact hp.trans hx

lemma transport (h : v ⨯₃ w ≠ 0) (hm : A.moments = data v w)
    (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ) :
    ∃ c : ℝ, v = (frame Φ)ᵀ *ᵥ grad B.M ∧ w = c • ((frame Φ)ᵀ *ᵥ grad B.J) := by
  have hs : First A.moments 1 := by rw [hm]; exact first h
  obtain ⟨ε,hε,ht⟩ := T.stationary (T.first hs).nonzero
  obtain ⟨_,_,_,_,_,N,he⟩ := T.match_origin hε ht
  obtain ⟨hM,hJ⟩ := normal_leading N hs.2
  rw [he,hm] at hM hJ
  change rot _ (ghMoment _ _ B.M 1) = seq v 1 at hM
  change (ε * (frame Φ).det) • rot _ (ghMoment _ _ B.J 1) = seq w 1 at hJ
  rw [dipole] at hM hJ
  exact ⟨_,vector_dipole hM.symm,vector_smul hJ.symm⟩

lemma independent_grad (h : v ⨯₃ w ≠ 0) (hm : A.moments = data v w)
    (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    {a b : ℝ} (he : a • grad B.M + b • grad B.J = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨c,hv,hw⟩ := transport h hm T
  have hn : v ⨯₃ ((frame Φ)ᵀ *ᵥ grad B.J) ≠ 0 := by
    intro he'
    exact h (by rw [hw,map_smul,he',smul_zero])
  have H := congrArg ((frame Φ)ᵀ *ᵥ ·) he
  rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_zero,← hv] at H
  constructor
  · have eq := congrArg (fun x => x ⨯₃ ((frame Φ)ᵀ *ᵥ grad B.J)) H
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self,
      smul_zero,add_zero,map_zero,LinearMap.zero_apply] at eq
    exact (smul_eq_zero.mp eq).resolve_right hn
  have eq := congrArg (crossProduct v) H
  rw [map_add,map_smul,map_smul,cross_self,smul_zero,zero_add,map_zero] at eq
  exact (smul_eq_zero.mp eq).resolve_right hn

/-- Even allowing arbitrary changes of origin, frame and time
orientation, no nonzero constant combination of the two potentials
can vanish identically near infinity. In particular no potential
rotation can yield a static pair. -/
theorem independent (h : v ⨯₃ w ≠ 0) (hm : A.moments = data v w)
    (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    {a b : ℝ} (he : ∀ᶠ x in puncture, a * B.M x + b * B.J x = 0) : a = 0 ∧ b = 0 := by
  have hu := B.mass.differentiableAt
  have hv := B.current.differentiableAt
  have hg : (fun x => a * B.M x + b * B.J x) =ᶠ[𝓝 0] fun _ => 0 := by
    have : puncture.NeBot := by unfold puncture; infer_instance
    apply Comparison.fill_eq he
    exact tendsto_nhds_unique_of_eventuallyEq
      (((hu.const_mul a).add (hv.const_mul b)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) tendsto_const_nhds he
  refine independent_grad h hm T (funext fun i => ?_)
  have hh := pd_congr hg i
  rw [pd_add (hu.const_mul _) (hv.const_mul _),pd_const_mul hu,pd_const_mul hv] at hh
  simpa [pd,grad] using hh

/-- The physical pair cannot be produced from any single potential
by a constant rotation. The scalar profile may be singular at the vertex. -/
theorem no_rotated_static (h : v ⨯₃ w ≠ 0) (hm : A.moments = data v w)
    (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ) (θ : ℝ) (F : Point → ℝ) :
    ¬ ∀ᶠ x in puncture, potentials B.Ω B.M B.J x 0 = Real.cos θ * F x ∧
      potentials B.Ω B.M B.J x 1 = Real.sin θ * F x := by
  intro he
  have hh : ∀ᶠ x in puncture, Real.sin θ * B.M x + -Real.cos θ * B.J x = 0 := by
    filter_upwards [he,B.chart.pos] with x hx hp
    change √(B.Ω x) * B.M x = _ ∧ √(B.Ω x) * B.J x = _ at hx
    apply mul_left_cancel₀ (Real.sqrt_pos_of_pos hp).ne'
    linear_combination Real.sin θ * hx.1 - Real.cos θ * hx.2
  obtain ⟨hs,hc⟩ := independent h hm T hh
  have hk := Real.sin_sq_add_cos_sq θ
  rw [neg_eq_zero] at hc
  simp [hs,hc] at hk

lemma infinitesimal (T : Link innerEnd innerEnd A.metric A.metric Φ Ψ)
    (he : ∀ᶠ p in innerEnd, spat (Φ p) = spat p) :
    ∀ᶠ p in innerEnd, HasFDerivAt (fun q => Φ q - q)
      (0 : Event →L[ℝ] Event) p := by
  filter_upwards [T.diff,T.metric,T.time,inner_stable he,A.time_negative] with p hd hm ht hs hn
  have hg : A.metric (Φ p) = A.metric p := by
    rw [Compact.metric,Fields.metric,stat4,stat4,hs.self_of_nhds]
  change spatL ∘ Φ =ᶠ[𝓝 p] spatL at hs
  have hf : spatL.comp (fderiv ℝ Φ p) = spatL :=
    ((spatL.hasFDerivAt.comp p hd.hasFDerivAt).congr_of_eventuallyEq hs.symm).unique
      spatL.hasFDerivAt
  have hid : fderiv ℝ Φ p = ContinuousLinearMap.id ℝ Event := by
    ext u : 1
    let e := fderiv ℝ Φ p u - u
    have hv : e 0 • vector = e := by
      have hz : space e = 0 := by
        dsimp only [e]
        rw [space,ContinuousLinearMap.comp_apply,map_sub,
          show spatL (fderiv ℝ Φ p u) = spatL u from DFunLike.congr_fun hf u,sub_self,map_zero]
      simpa only [hz,map_zero,zero_add] using split_event e
    have hz : e ⬝ᵥ (A.metric p *ᵥ vector) = 0 := by
      have hh := pairing_pull hd hm u vector
      rw [ht,hg] at hh
      exact (sub_dotProduct _ _ _).trans (sub_eq_zero.mpr hh.symm)
    rw [← hv,smul_dotProduct,vector_norm,smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hn.ne,zero_smul] at hv
    exact sub_eq_zero.mp hv.symm
  have hh := hd.hasFDerivAt.sub (hasFDerivAt_id p)
  rw [hid,sub_self] at hh
  exact hh

def region (r : ℝ) : Set Event := {p | ‖spat p‖ ∈ Ioo 0 r}

lemma region_open (r : ℝ) : IsOpen (region r) :=
  isOpen_Ioo.preimage spatL.continuous.norm

lemma region_connected (r : ℝ) : IsPreconnected (region r) := by
  have hr : 1 < Module.rank ℝ Point := by
    rw [← Module.finrank_eq_rank]
    norm_num [Point]
  let F : ℝ × ℝ × Point → Event :=
    fun z => includeSpace (toLpL (z.2.1 • z.2.2)) + z.1 • vector
  have hc : Continuous F := by unfold F; fun_prop
  have he : F '' (univ ×ˢ Ioo 0 r ×ˢ Metric.sphere (0:Point) 1) = region r := by
    ext p
    constructor
    · rintro ⟨⟨t,s,x⟩,⟨_,hs,hx⟩,rfl⟩
      change ‖spat (slice (s • x) + t • vector)‖ ∈ Ioo 0 r
      have hx' : ‖x‖ = 1 := by simpa using hx
      rw [← spatL_apply,map_add,map_smul,vector,spatL_single_zero,smul_zero,add_zero,
        spatL_apply,spat_slice,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1,hx',mul_one]
      exact hs
    intro hp
    change ‖spat p‖ ∈ Ioo 0 r at hp
    refine ⟨(p 0,‖spat p‖,‖spat p‖⁻¹ • spat p),⟨mem_univ _,hp,?_⟩,?_⟩
    · simp [norm_smul,inv_mul_cancel₀ hp.1.ne']
    change includeSpace (toLpL (‖spat p‖ • ‖spat p‖⁻¹ • spat p)) + p 0 • vector = p
    rw [smul_inv_smul₀ hp.1.ne']
    exact split_event p
  rw [← he]
  exact (isPreconnected_univ.prod
    (isPreconnected_Ioo.prod (isPreconnected_sphere hr _ _))).image F hc.continuousOn

lemma eventually_region {P : Event → Prop} (hP : ∀ᶠ p in innerEnd, P p) :
    ∃ r : ℝ, (∀ p ∈ region r, P p) ∧ ∀ᶠ p in innerEnd, p ∈ region r := by
  rw [innerEnd,eventually_comap,puncture,eventually_nhdsWithin_iff] at hP
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨r,?_,?_⟩
  · intro p hp
    change ‖spat p‖ ∈ Ioo 0 r at hp
    exact he (show spat p ∈ Metric.ball (0:Point) r by simpa using hp.2) (norm_pos_iff.mp hp.1) _ rfl
  rw [innerEnd,eventually_comap]
  filter_upwards [puncture_nonzero,(eventually_mem_set.mpr (Metric.ball_mem_nhds (0:Point) hr)).filter_mono
    nhdsWithin_le_nhds] with x hx hu
  rintro p rfl
  exact ⟨norm_pos_iff.mpr hx,by simpa using hu⟩

/-- Full oriented symmetry statement on the 4-dimensional germ. -/
theorem time_translation (h : v ⨯₃ w ≠ 0) (hm : A.moments = data v w)
    (T : Bare innerEnd innerEnd A.metric A.metric Φ Ψ)
    (ho : Oriented innerEnd Φ) (hf : Future innerEnd A.metric Φ) :
    ∃ c : ℝ, ∀ᶠ p in innerEnd, Φ p = p + c • vector := by
  have hn : A.moments ≠ 0 := by rw [hm]; exact (first h).nonzero
  have he := spatial_identity h hm T ho hf
  have hd := infinitesimal (T.future_link hn hf) he
  obtain ⟨r,hr,hs⟩ := eventually_region hd
  have : puncture.NeBot := by unfold puncture; infer_instance
  have : innerEnd.NeBot := (slice_tendsto puncture).neBot
  obtain ⟨q,hq,hq'⟩ := (hs.and he).exists
  refine ⟨(Φ q - q) 0,?_⟩
  have hz : space (Φ q - q) = 0 := by
    rw [map_sub,space_eq,space_eq,hq',sub_self]
  have hx := split_event (Φ q - q)
  rw [hz,map_zero,zero_add] at hx
  filter_upwards [hs] with p hp
  have hf := (region_open r).is_const_of_fderiv_eq_zero (region_connected r)
    (fun x h => (hr x h).differentiableAt.differentiableWithinAt) (fun x h => (hr x h).fderiv)
    hp hq
  rw [hx,add_comm]
  exact sub_eq_iff_eq_add.mp hf

/-- All prescribed nonparallel pairs occur. No oriented time-oriented
self-isometry can rotate the spatial axes. The obstruction to obtaining
the potentials from static data survives even isometries reversing
either orientation. -/
theorem realize (h : v ⨯₃ w ≠ 0) :
    ∃ A : Punctured.Compact, A.moments = data v w ∧ Centered A.moments ∧
      (∀ Φ Ψ, Bare innerEnd innerEnd A.metric A.metric Φ Ψ →
        Oriented innerEnd Φ → Future innerEnd A.metric Φ →
        ∃ c : ℝ, ∀ᶠ p in innerEnd, Φ p = p + c • vector) ∧
      ∀ (B : Punctured.Compact) Φ Ψ, Bare innerEnd innerEnd A.metric B.metric Φ Ψ →
        ∀ (θ : ℝ) (F : Point → ℝ), ¬ ∀ᶠ x in puncture,
          potentials B.Ω B.M B.J x 0 = Real.cos θ * F x ∧
          potentials B.Ω B.M B.J x 1 = Real.sin θ * F x := by
  obtain ⟨A,hm⟩ := Compact.realize (admissible v w)
  exact ⟨A,hm,hm.symm ▸ centered h,fun _ _ => time_translation h hm,
    fun _ _ _ => no_rotated_static h hm⟩

end StationaryEnds.Dipole
