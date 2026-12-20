module

public import StationaryEnds.UnrestrictedUniqueness

/-!
# The Banach algebra of analytic germs in Lemma 5

The weighted arrays are representatives. Quotient by equality in every
homogeneous degree, or equivalently equality of the evaluated analytic
germs. The ideal is closed by continuity of each finite coefficient
functional. The resulting Banach algebra uses precisely the infimum
norm over representations.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.GermQuotient

open Set Filter Topology XSpace
open scoped ContDiff Classical

abbrev Point := Fin 3 → ℝ
variable {p q n : ℕ} {f g : XSpace p} {x : Point}

/-- The degree-wise evaluation kernel. -/
def null (p : ℕ) : Ideal (XSpace p) where
  carrier := {f | ∀ y : Point, radJet p y f = 0}
  zero_mem' := fun y => map_zero _
  add_mem' := by
    intro f g hf hg y
    rw [map_add,hf y,hg y,add_zero]
  smul_mem' := by
    intro f g hg y
    rw [smul_eq_mul,map_mul,hg y,mul_zero]

lemma mem_null : f ∈ null p ↔ ∀ y : Point, radJet p y f = 0 := Iff.rfl

lemma mem_null_iff_coeff : f ∈ null p ↔ ∀ n y, radCoeffL p n y f = 0 := by
  constructor
  · intro hf n y
    rw [← coeff_radJet,mem_null.mp hf y,map_zero]
  intro h y
  ext n
  rw [coeff_radJet,h n y,map_zero]

instance closed_null (p : ℕ) : IsClosed (null p : Set (XSpace p)) := by
  have he : (null p : Set (XSpace p)) =
      ⋂ n, ⋂ y, {f | radCoeffL p n y f = 0} := by
    ext f
    simpa only [Set.mem_iInter,Set.mem_ofPred_eq] using! (mem_null_iff_coeff (f := f))
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (ContinuousLinearMap.continuous _) continuous_const

lemma eval_zero (hf : f ∈ null p) (hx : InBox x) : evalX f x = 0 :=
  evalX_eq_zero_of_radJet hx (mem_null.mp hf x)

lemma germ_zero (hf : f ∈ null p) : evalX f =ᶠ[𝓝 0] 0 := by
  filter_upwards [isOpen_openCube.mem_nhds zero_mem_openCube] with y hy
  exact eval_zero hf (inBox_of_mem_openCube hy)

lemma jet_zero (hf : evalX f =ᶠ[𝓝 0] 0) (n : ℕ) : jetAtZero n f = 0 := by
  rw [← taylorTensor_evalX,taylorTensor_congr hf,taylorTensor_zero_fun]

lemma mem_null_of_jets (h : ∀ n, jetAtZero n f = 0) : f ∈ null p := by
  apply mem_null_iff_coeff.mpr
  intro n y
  rw [radCoeffL_apply,← jetSeries_diag,jetSeries,h,smul_zero,tensorML_apply]
  simp

theorem mem_null_iff_germ : f ∈ null p ↔ evalX f =ᶠ[𝓝 0] 0 :=
  ⟨germ_zero,fun h => mem_null_of_jets (jet_zero h)⟩

/-- The manuscript's normed quotient, one for each weight. -/
abbrev X (p : ℕ) := XSpace p ⧸ null p

def proj (p : ℕ) := Ideal.Quotient.mkₐ ℝ (null p)

lemma proj_zero : proj p f = 0 ↔ f ∈ null p :=
  Ideal.Quotient.eq_zero_iff_mem

lemma proj_eq : proj p f = proj p g ↔ evalX f =ᶠ[𝓝 0] evalX g := by
  rw [← sub_eq_zero,← map_sub,proj_zero,mem_null_iff_germ]
  apply Filter.eventually_congr
  filter_upwards [isOpen_openCube.mem_nhds zero_mem_openCube] with y hy
  change evalX (f-g) y = 0 ↔ evalX f y = evalX g y
  rw [evalX_sub _ _ (inBox_of_mem_openCube hy),sub_eq_zero]

lemma proj_surj (p : ℕ) : Function.Surjective (proj p) := Ideal.Quotient.mk_surjective

lemma norm_proj_le (f : XSpace p) : ‖proj p f‖ ≤ ‖f‖ :=
  Ideal.Quotient.norm_mk_le _ _

lemma near_repr (a : X p) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : XSpace p, proj p f = a ∧ ‖f‖ < ‖a‖ + ε :=
  Ideal.Quotient.norm_mk_lt a hε

theorem norm_eq (a : X p) : ‖a‖ = sInf {t : ℝ | ∃ f, proj p f = a ∧ ‖f‖ = t} := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  have hb : BddBelow {t : ℝ | ∃ g, proj p g = proj p f ∧ ‖g‖ = t} := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact norm_nonneg _
  refine le_antisymm (le_csInf ⟨_,f,rfl,rfl⟩ ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · rintro _ ⟨g,hg,rfl⟩
    rw [← hg]
    exact norm_proj_le _
  obtain ⟨g,hg,ht⟩ := near_repr (proj p f) hε
  exact (csInf_le hb (show ‖g‖ ∈ {t : ℝ | ∃ g, proj p g = proj p f ∧ ‖g‖ = t}
    from ⟨g,hg,rfl⟩)).trans ht.le

theorem quotient_norm (f : XSpace p) :
    ‖proj p f‖ = sInf {t : ℝ | ∃ g : XSpace p, evalX g =ᶠ[𝓝 0] evalX f ∧
      ∑' m, |coeff g m| * idxWeight p m = t} := by
  rw [norm_eq]
  simp_rw [proj_eq,norm_eq_tsum]

def evaluate (p : ℕ) (x : Point) (hx : InBox x) : X p →ₐ[ℝ] ℝ :=
  Ideal.Quotient.liftₐ (null p) (evalAlg p x hx) (fun _ hf => eval_zero hf hx)

lemma evaluate_proj (hx : InBox x) (f : XSpace p) : evaluate p x hx (proj p f) = evalX f x := rfl

lemma abs_evaluate_le (hx : InBox x) (a : X p) : |evaluate p x hx a| ≤ ‖a‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f,rfl,hf⟩ := near_repr a hε
  exact (abs_evalX_le f hx).trans hf.le

instance norm_one_class (p : ℕ) : NormOneClass (X p) where
  norm_one := by
    apply le_antisymm
    · have h := norm_proj_le (1 : XSpace p)
      simpa using h
    have h := abs_evaluate_le inBox_zero (1 : X p)
    rwa [map_one,abs_one] at h

/-- Evaluation on the common open cube produces genuine analytic
functions. Outside it no continuation is prescribed. -/
def value (a : X p) (x : Point) := if h : InBox x then evaluate p x h a else 0

lemma value_proj (hx : InBox x) (f : XSpace p) : value (proj p f) x = evalX f x := by
  rw [value,dite_eq_left hx,evaluate_proj]

lemma near_proj {x : Point} (hx : x ∈ openCube) (f : XSpace p) :
    value (proj p f) =ᶠ[𝓝 x] evalX f := by
  filter_upwards [isOpen_openCube.mem_nhds hx] with y hy
  exact value_proj (inBox_of_mem_openCube hy) f

theorem analytic_value (a : X p) : AnalyticOnNhd ℝ (value a) openCube := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  intro x hx
  exact (analyticOnNhd_evalX f x hx).congr (near_proj hx f).symm

theorem eq_iff_germ (a b : X p) : a = b ↔ value a =ᶠ[𝓝 0] value b := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  obtain ⟨g,rfl⟩ := proj_surj p b
  rw [proj_eq]
  have hf := near_proj zero_mem_openCube f
  have hg := near_proj zero_mem_openCube g
  exact ⟨fun h => (hf.trans h).trans hg.symm,fun h => (hf.symm.trans h).trans hg⟩

variable (T : XSpace p →L[ℝ] XSpace q) (hT : ∀ f ∈ null p, T f ∈ null q)

def linearMap (T : XSpace p →L[ℝ] XSpace q) (hT : ∀ f ∈ null p, T f ∈ null q) :
    X p →ₗ[ℝ] X q :=
  ((null p).restrictScalars ℝ).liftQ ((proj q).toLinearMap.comp T.toLinearMap)
    (fun f hf => proj_zero.mpr (hT f hf))

lemma linearMap_proj (f : XSpace p) : linearMap T hT (proj p f) = proj q (T f) := rfl

lemma linearMap_bound (a : X p) : ‖linearMap T hT a‖ ≤ ‖T‖ * ‖a‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f,rfl,hf⟩ := near_repr a (show 0 < ε / (‖T‖ + 1) by positivity)
  rw [linearMap_proj]
  refine (norm_proj_le _).trans ((T.le_opNorm f).trans ?_)
  have h := (lt_div_iff₀ (show 0 < ‖T‖+1 by positivity)).mp
    (sub_lt_iff_lt_add'.mpr hf)
  nlinarith [norm_proj_le f]

def descend (T : XSpace p →L[ℝ] XSpace q) (hT : ∀ f ∈ null p, T f ∈ null q) :
    X p →L[ℝ] X q := (linearMap T hT).mkContinuous ‖T‖ (linearMap_bound T hT)

lemma descend_proj (f : XSpace p) : descend T hT (proj p f) = proj q (T f) := rfl

lemma norm_descend : ‖descend T hT‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (linearMap_bound T hT)

/-! ### Homogeneous terms, differentiation and Euler inverses -/

/-- The degree-`n` homogeneous component evaluated at a point. -/
def homogeneous (p n : ℕ) (x : Point) : X p →ₗ[ℝ] ℝ :=
  ((null p).restrictScalars ℝ).liftQ (radCoeffL p n x).toLinearMap
    (fun _ hf => mem_null_iff_coeff.mp hf n x)

lemma homogeneous_proj (p n : ℕ) (x : Point) (f : XSpace p) :
    homogeneous p n x (proj p f) = radCoeffL p n x f := rfl

theorem ext_zero (a : X p) : a = 0 ↔ ∀ n y, homogeneous p n y a = 0 := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  exact proj_zero.trans mem_null_iff_coeff

theorem series (a : X p) (hx : InBox x) :
    HasSum (fun n => homogeneous p n x a) (value a x) := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  rw [value_proj hx]
  simpa only [coeff_radJet,homogeneous_proj] using hasSum_radJet f hx

lemma deriv_null (p : ℕ) (i : Fin 3) (f : XSpace (p+1)) (hf : f ∈ null (p+1)) :
    pderivX p i f ∈ null p := by
  apply mem_null_iff_germ.mpr
  filter_upwards [openCube_mem_nhds zero_mem_openCube,(germ_zero hf).eventually_nhds] with y hy he
  change evalX (pderivX p i f) y = 0
  rw [← pd_evalX _ hy,pd_congr he]
  change pd i (fun _ => (0:ℝ)) y = 0
  simp [pd]

def partialX (p : ℕ) (i : Fin 3) : X (p+1) →L[ℝ] X p :=
  descend _ (deriv_null p i)

lemma norm_partialX (p : ℕ) (i : Fin 3) : ‖partialX p i‖ ≤ 3 :=
  (norm_descend _ _).trans (norm_pderivX_le i)

theorem partialX_spec (i : Fin 3) (a : X (p+1)) (hx : x ∈ openCube) :
    value (partialX p i a) x = pd i (value a) x := by
  obtain ⟨f,rfl⟩ := proj_surj (p+1) a
  rw [partialX,descend_proj,value_proj (inBox_of_mem_openCube hx),pd_congr (near_proj hx f),
    pd_evalX _ hx]

lemma plus_null (p : ℕ) (c : ℝ) (hc : 0 < c) (f : XSpace p) (hf : f ∈ null p) :
    eulerPlusInv p c hc f ∈ null p := by
  intro y
  ext n
  rw [coeff_radJet_eulerPlusInv,mem_null.mp hf y,map_zero,zero_div]

def radial (p : ℕ) (c : ℝ) (hc : 0 < c) : X p →L[ℝ] X p :=
  descend _ (plus_null p c hc)

lemma norm_radial (p : ℕ) {c : ℝ} (hc : 0 < c) : ‖radial p c hc‖ ≤ 1/c :=
  (norm_descend _ _).trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_eulerPlusInv_apply_le c hc))

theorem radial_spec (a : X p) {c : ℝ} (hc : 0 < c) (n : ℕ) (y : Point) :
    (n+c) * homogeneous p n y (radial p c hc a) = homogeneous p n y a := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  rw [radial,descend_proj,homogeneous_proj,homogeneous_proj,
    ← coeff_radJet,← coeff_radJet,coeff_radJet_eulerPlusInv]
  field_simp

lemma minus_degree (n : ℕ) (y : Point) (f : XSpace 0) :
    radCoeffL 1 n y (eulerMinusOneInv f) =
      if 2 ≤ n then radCoeffL 0 n y f / (n-1) else 0 := by
  rw [radCoeffL_apply,radCoeffL_apply]
  split
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_eulerMinusOneInv,mem_degSet.mp hm,ite_eq_left ‹2 ≤ n›]
    ring
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_eulerMinusOneInv,mem_degSet.mp hm,ite_eq_right ‹¬ 2 ≤ n›,zero_mul]

lemma minus_null (f : XSpace 0) (hf : f ∈ null 0) : eulerMinusOneInv f ∈ null 1 := by
  refine mem_null_iff_coeff.mpr fun n y => ?_
  rw [minus_degree,mem_null_iff_coeff.mp hf n y]
  split <;> simp

def radialMinus : X 0 →L[ℝ] X 1 := descend _ minus_null

lemma norm_radialMinus : ‖radialMinus‖ ≤ 3 :=
  (norm_descend _ _).trans (ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    norm_eulerMinusOneInv_apply_le)

theorem radialMinus_spec (a : X 0) (h : ∀ n < 2, ∀ y, homogeneous 0 n y a = 0)
    (n : ℕ) (y : Point) :
    ((n:ℝ)-1) * homogeneous 1 n y (radialMinus a) = homogeneous 0 n y a := by
  obtain ⟨f,rfl⟩ := proj_surj 0 a
  rw [radialMinus,descend_proj,homogeneous_proj,minus_degree]
  split
  · have hn : (2:ℝ) ≤ n := by exact_mod_cast ‹2 ≤ n›
    rw [homogeneous_proj,mul_div_cancel₀ _ (by linarith : (n:ℝ)-1 ≠ 0)]
  rw [mul_zero,h n (by omega)]

/-! ### Laplace inversion modulo the evaluation kernel -/

def jet (p n : ℕ) : X p →ₗ[ℝ] Tensor n :=
  ((null p).restrictScalars ℝ).liftQ (jetL p n).toLinearMap
    (fun _ hf => jet_zero (germ_zero hf) n)

lemma jet_proj (n : ℕ) (f : XSpace p) : jet p n (proj p f) = jetAtZero n f := rfl

lemma jet_value (n : ℕ) (a : X p) : jet p n a = taylorTensor n (value a) := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  rw [taylorTensor_congr (near_proj zero_mem_openCube _),taylorTensor_evalX,jet_proj]

lemma jet_symm (n : ℕ) (a : X p) : IsSymm (jet p n a) := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  exact isSymm_jetAtZero n f

lemma harmonic_trace {f : XSpace 2} (hf : lapX f ∈ null 0) (n : ℕ) :
    IsTraceFree (jetAtZero n f) := by
  rcases n with _|(_|n)
  · exact Unrestricted.isTraceFree_of_lt_two (by decide) _
  · exact Unrestricted.isTraceFree_of_lt_two (by decide) _
  rw [← taylorTensor_evalX]
  refine Unrestricted.isTraceFree_taylorTensor isOpen_openCube zero_mem_openCube
    (analyticOnNhd_evalX f) ((Unrestricted.isO_zero _).congr ?_)
  filter_upwards [openCube_mem_nhds zero_mem_openCube,germ_zero hf] with x hx he
  rw [flatLap_evalX _ hx]
  exact he.symm

lemma inverse_null (f : XSpace 0) (hf : f ∈ null 0) : lapInv f ∈ null 2 := by
  have h₀ : lapX (lapInv f) ∈ null 0 := by
    apply mem_null_iff_germ.mpr
    filter_upwards [openCube_mem_nhds zero_mem_openCube,germ_zero hf] with x hx he
    rw [evalX_lapX_lapInv _ (inBox_of_mem_openCube hx)]
    exact he
  refine mem_null_of_jets fun n => ?_
  have hh : jetAtZero n (lapInv f) ∈ stf n :=
    ⟨isSymm_jetAtZero n _,harmonic_trace h₀ n⟩
  rw [← stfProj_of_mem hh]
  exact stfProj_jetAtZero_of_isSDivisible (isSDivisible_lapInv f) n

lemma laplace_null (f : XSpace 2) (hf : f ∈ null 2) : lapX f ∈ null 0 := by
  rw [lapX_apply]
  exact Submodule.sum_mem _ fun i _ => deriv_null 0 i _ (deriv_null 1 i _ hf)

def laplace : X 2 →L[ℝ] X 0 := descend lapX laplace_null

def inverse : X 0 →L[ℝ] X 2 := descend lapInv inverse_null

theorem laplace_spec (a : X 2) (hx : x ∈ openCube) :
    value (laplace a) x = flatLap (value a) x := by
  obtain ⟨f,rfl⟩ := proj_surj 2 a
  rw [laplace,descend_proj,value_proj (inBox_of_mem_openCube hx),← flatLap_evalX _ hx]
  refine Finset.sum_congr rfl fun i _ => pd_congr ?_ _
  exact ((near_proj hx f).symm.eventually_nhds).mono fun _ h => pd_congr h i

theorem laplace_inverse (a : X 0) : laplace (inverse a) = a := by
  obtain ⟨f,rfl⟩ := proj_surj 0 a
  rw [inverse,laplace,descend_proj,descend_proj,proj_eq]
  filter_upwards [openCube_mem_nhds zero_mem_openCube] with x hx
  exact evalX_lapX_lapInv _ (inBox_of_mem_openCube hx)

lemma norm_inverse_le : ‖inverse‖ ≤ 3/4 :=
  (norm_descend _ _).trans_eq norm_lapInv

/-- Every homogeneous term has the factor `s=x₁²+x₂²+x₃²`.
The scalar factorial in the Taylor formula does not affect divisibility. -/
def Divisible (a : X p) : Prop := ∀ n, rsq ∣ wordPoly (jet p n a)

lemma Divisible.sub {a b : X p} (ha : Divisible a) (hb : Divisible b) :
    Divisible (a-b) := by
  intro n
  rw [map_sub]
  have hh : wordPoly (jet p n a - jet p n b) =
      wordPoly (jet p n a) - wordPoly (jet p n b) := by
    simp [wordPoly,sub_smul,Finset.sum_sub_distrib]
  rw [hh]
  exact dvd_sub (ha n) (hb n)

theorem inverse_divisible (a : X 0) : Divisible (inverse a) := by
  obtain ⟨f,rfl⟩ := proj_surj 0 a
  intro n
  rw [inverse,descend_proj,jet_proj]
  have hh := stfProj_jetAtZero_of_isSDivisible (isSDivisible_lapInv f) n
  by_cases hn : n < 2
  · have hm : jetAtZero n (lapInv f) ∈ stf n :=
      ⟨isSymm_jetAtZero n _,Unrestricted.isTraceFree_of_lt_two hn _⟩
    rw [stfProj_of_mem hm] at hh
    rw [hh]
    simp [wordPoly]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
  rw [Nat.add_comm] at hh ⊢
  obtain ⟨T,hT⟩ := exists_eq_deltaLift_of_stfProj_eq_zero (isSymm_jetAtZero _ _) hh
  rw [hT]
  change rsq ∣ wordPoly (symz (tprod T delta2))
  rw [wordPoly_symz,wordPoly_tprod,wordPoly_delta2]
  exact dvd_mul_left _ _

lemma harmonic_zero {a : X 2} (hd : Divisible a) (hl : laplace a = 0) : a = 0 := by
  obtain ⟨f,rfl⟩ := proj_surj 2 a
  rw [laplace,descend_proj,proj_zero] at hl
  apply proj_zero.mpr
  refine mem_null_of_jets fun n => ?_
  have hs := isSymm_jetAtZero n f
  apply eq_zero_of_wordPoly_eq_zero hs
  have h₁ := isHomogeneous_wordPoly (jetAtZero n f)
  have h₂ := lapA_wordPoly (show jetAtZero n f ∈ stf n from ⟨hs,harmonic_trace hl n⟩)
  obtain ⟨P,hP⟩ := hd n
  rw [jet_proj,← pow_one rsq] at hP
  rw [hP] at h₁ h₂ ⊢
  have hz : P = 0 := by
    by_cases hn : n < 2
    · exact eq_zero_of_isHomogeneous_lt h₁ hn
    exact eq_zero_of_harmonic_rsq_pow_mul (n-2) 1 P le_rfl
      (by rwa [show n - 2 + 2 * 1 = n by omega]) h₂
  rw [hz,mul_zero]

theorem inverse_unique (a : X 0) (b : X 2) (hb : Divisible b) (hl : laplace b = a) :
    b = inverse a := by
  apply sub_eq_zero.mp
  apply harmonic_zero (hb.sub (inverse_divisible a))
  rw [map_sub,laplace_inverse,hl,sub_self]

/-! ### A sharp lower bound from degree two -/

/-- Evaluate the homogeneous quadratic on this axis. This does not
evaluate the infinite series away from its domain of convergence. -/
def axis : Point := ![1,0,0]

lemma rad_axis : radS axis = 1 := by
  simp [radS_eq_sum,axis,Fin.sum_univ_three]

lemma mono_axis (m : QIdx) : |mono axis m| ≤ 1 := by
  rw [mono,rad_axis,one_pow,mul_one,Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  fin_cases i <;> simp [axis]

lemma quadratic_weight {m : QIdx} (h : qDeg m = 2) : 9/2 ≤ idxWeight 2 m := by
  have hu := two_snd_le_qDeg m
  rw [idxWeight,h]
  rcases (show m.2 = 0 ∨ m.2 = 1 from by omega) with h'|h' <;>
    norm_num [qWeight,h']

lemma quadratic_bound (f : XSpace 2) :
    9/2 * |radCoeffL 2 2 axis f| ≤ ‖f‖ := by
  rw [radCoeffL_apply,norm_eq_tsum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 9/2)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (Summable.sum_le_tsum _ (fun m _ =>
    mul_nonneg (abs_nonneg _) (idxWeight_pos 2 m).le) (summable_coeff f))
  intro m hm
  rw [abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (by norm_num) (mono_axis m)).trans
      (quadratic_weight (mem_degSet.mp hm))) (abs_nonneg _)

lemma axis_bound (a : X 2) :
    9/2 * |homogeneous 2 2 axis a| ≤ ‖a‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f,rfl,hf⟩ := near_repr a hε
  exact (quadratic_bound f).trans hf.le

lemma inverse_one :
    inverse 1 = (6:ℝ)⁻¹ • proj 2 (XSpace.single 2 (0,1) 1) := by
  rw [← map_one (proj 0),inverse,descend_proj,XSpace.one_def,
    lapInv_single,one_smul,liftPoly_zero,map_smul,toX_single,map_smul]

theorem norm_inverse_one : ‖inverse 1‖ = 3/4 := by
  apply le_antisymm
  · simpa using (inverse.le_opNorm 1).trans
      (mul_le_mul_of_nonneg_right norm_inverse_le (norm_nonneg _))
  have h := axis_bound (inverse 1)
  have he : homogeneous 2 2 axis (inverse 1) = 1/6 := by
    rw [inverse_one,map_smul,smul_eq_mul,homogeneous_proj,radCoeffL_single]
    norm_num [qDeg,mono,rad_axis]
  rw [he] at h
  norm_num at h
  exact h

/-- Sharp norm on the quotient. -/
theorem norm_inverse : ‖inverse‖ = 3/4 := by
  refine le_antisymm norm_inverse_le ?_
  have h := inverse.le_opNorm 1
  rwa [norm_inverse_one,norm_one,mul_one] at h

/-- Lemma 5 on the quotient, for the unique inverse with the prescribed
range. The bound is attained on the constant function. -/
theorem sharp_inverse :
    ∃ L : X 0 →L[ℝ] X 2, ‖L‖ = 3/4 ∧ ‖L 1‖ = 3/4 ∧
      (∀ a, Divisible (L a) ∧ laplace (L a) = a ∧
        ∀ x ∈ openCube, flatLap (value (L a)) x = value a x) ∧
      ∀ K : X 0 →L[ℝ] X 2, (∀ a, Divisible (K a) ∧ laplace (K a) = a) → K = L := by
  refine ⟨inverse,norm_inverse,norm_inverse_one,fun a =>
    ⟨inverse_divisible a,laplace_inverse a,?_⟩,?_⟩
  · intro y hy
    rw [← laplace_spec _ hy,laplace_inverse]
  intro K hK
  exact ContinuousLinearMap.ext fun a => inverse_unique a (K a) (hK a).1 (hK a).2

theorem calculus (p : ℕ) :
    (∀ a b : X p, ‖a*b‖ ≤ ‖a‖*‖b‖) ∧ (∀ i, ‖partialX p i‖ ≤ 3) ∧
    (∀ c, ∀ hc : 1 ≤ c, ‖radial p c (zero_lt_one.trans_le hc)‖ ≤ 1) ∧
    ‖radialMinus‖ ≤ 3 :=
  ⟨norm_mul_le,norm_partialX p,fun _ hc =>
    (norm_radial p (zero_lt_one.trans_le hc)).trans
      ((div_le_one (zero_lt_one.trans_le hc)).mpr hc),norm_radialMinus⟩
end StationaryEnds.GermQuotient
