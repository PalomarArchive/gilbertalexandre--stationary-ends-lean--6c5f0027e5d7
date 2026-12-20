module

public import StationaryEnds.Completion.SurfaceDevelopment

/-!
# The developing map is an open conformal immersion

Adding a normal coordinate gives an ambient local inverse. The short
normal chord estimate forces its second coordinate to vanish on the
surface. This proves relative openness and local injectivity.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Lift

open MetricConnection

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f u : E3 → ℝ} {p : Flag} {A : ChristoffelField}

abbrev Chart := ℝ × ℝ

namespace Development

variable (D : Development C f u S) (hp : p ∈ flags S g f)

def chart (p : Flag) (z : Chart) := (D.run p z).1

include hp

theorem chart_mem (z : Chart) : D.chart p z ∈ S := (D.stays _ hp z).1

theorem chart_zero : D.chart p 0 = p.1 := congrArg Prod.fst (D.zero _ hp)

theorem chart_smooth : ContDiff ℝ 2 (D.chart p) := (D.smooth _ hp).fst

theorem chart_deriv (z a : Chart) :
    fderiv ℝ (D.chart p) z a = columns (X u (D.run p z)) (Y u (D.run p z)) a := by
  have hd := (ContinuousLinearMap.fst ℝ E3 Basis2).hasFDerivAt.comp z (D.solve _ hp z)
  exact DFunLike.congr_fun hd.fderiv a

theorem conformal (z a b : Chart) :
    g (D.chart p z) (fderiv ℝ (D.chart p) z a) (fderiv ℝ (D.chart p) z b) =
    Real.exp (-2 * u (D.chart p z)) * (a.1*b.1+a.2*b.2) := by
  have h := (D.stays _ hp z).2
  rw [D.chart_deriv hp,D.chart_deriv hp,
    show -2*u (D.chart p z) = -u (D.chart p z) + -u (D.chart p z) by ring,Real.exp_add]
  simp only [chart,columns_apply,X,Y,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    h.aa,h.ab,h.ba,h.bb]
  ring

theorem tangent (z a : Chart) :
    ⟪Surface.normal f (D.chart p z),fderiv ℝ (D.chart p) z a⟫ = 0 := by
  have h := (D.stays _ hp z).2
  simp only [D.chart_deriv hp,chart,normal_dot,columns_apply,X,Y,map_add,map_smul,
    h.left,h.right,smul_zero,add_zero,mul_zero]

theorem immersion (z : Chart) : Function.Injective (fderiv ℝ (D.chart p) z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a he
  have h := D.conformal hp z a a
  rw [he,map_zero,← sq,← sq] at h
  obtain ⟨h₁,h₂⟩ := squares.mp ((mul_eq_zero.mp h.symm).resolve_left (Real.exp_ne_zero _))
  exact Prod.ext h₁ h₂

end Development

variable {N : E3 → E3} {P : Chart → E3} {z : Chart}

def thicken (N : E3 → E3) (P : Chart → E3) (q : Chart × ℝ) :=
  P q.1 + q.2 • N (P q.1)

theorem thicken_zero (N : E3 → E3) (P : Chart → E3) (z : Chart) :
    thicken N P (z,0) = P z := by simp [thicken]

theorem thicken_smooth (hN : ContDiffAt ℝ ∞ N (P z)) (hP : ContDiff ℝ 2 P) :
    ContDiffAt ℝ 2 (thicken N P) (z,0) := by
  have hd : ContDiffAt ℝ 2 (fun q : Chart × ℝ => P q.1) (z,0) :=
    (hP.comp contDiff_fst).contDiffAt
  exact hd.add (contDiffAt_snd.smul ((hN.of_le (by simp)).comp (z,0) hd))

theorem thicken_deriv (hN : ContDiffAt ℝ ∞ N (P z)) (hP : ContDiff ℝ 2 P)
    (a : Chart) (v : ℝ) :
    fderiv ℝ (thicken N P) (z,0) (a,v) = fderiv ℝ P z a + v • N (P z) := by
  have h₁ := ((hP.differentiable (by norm_num)) z).hasFDerivAt.comp (z,(0:ℝ))
    (ContinuousLinearMap.fst ℝ Chart ℝ).hasFDerivAt
  have h₂ := (ContinuousLinearMap.snd ℝ Chart ℝ).hasFDerivAt (x := (z,0))
  have hg := (hN.differentiableAt (by simp)).hasFDerivAt.comp (z,(0:ℝ)) h₁
  have he := (h₁.fun_add (h₂.fun_smul hg)).fderiv
  exact (DFunLike.congr_fun he (a,v)).trans (by simp)

theorem thicken_iso (hN : ContDiffAt ℝ ∞ N (P z)) (hP : ContDiff ℝ 2 P)
    (hn : ‖N (P z)‖ = 1) (ht : ∀ a, ⟪N (P z),fderiv ℝ P z a⟫ = 0)
    (hi : Function.Injective (fderiv ℝ P z)) :
    ∃ L : (Chart × ℝ) ≃L[ℝ] E3, HasFDerivAt (thicken N P) (L : _ →L[ℝ] _) (z,0) := by
  let A := fderiv ℝ (thicken N P) (z,0)
  have hj : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,t⟩ he
    change fderiv ℝ (thicken N P) (z,0) (a,t) = 0 at he
    rw [thicken_deriv hN hP] at he
    have hz := congrArg (inner ℝ (N (P z))) he
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,ht] at hz
    have h₀ : t = 0 := by simpa using hz
    subst t
    rw [zero_smul,add_zero] at he
    exact Prod.ext (hi (he.trans (map_zero _).symm)) rfl
  have hr : Module.finrank ℝ (Chart × ℝ) = Module.finrank ℝ E3 := by
    simp [Chart,E3,Module.finrank_prod]
  let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hj))
  exact ⟨L,((thicken_smooth hN hP).differentiableAt (by simp)).hasFDerivAt⟩

theorem short_normal {K : ℝ} (B : Bounded S N K) {x : E3} (hx : x ∈ S)
    {t : ℝ} (ht : K * |t| < 1) (hy : x + t • N x ∈ S) : t = 0 := by
  have hb := B.chord _ hx _ hy
  rw [show x - (x + t • N x) = -(t • N x) by abel,inner_neg_right,abs_neg,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,norm_smul,B.unit hx,
    Real.norm_eq_abs,one_pow,mul_one,mul_one,sq,← mul_assoc] at hb
  by_contra hn
  exact (not_lt.mpr hb) (by simpa using mul_lt_mul_of_pos_right ht (abs_pos.mpr hn))

theorem chart_lift (B : Embedded S N) (hP : ContDiff ℝ 2 P) (hm : ∀ z, P z ∈ S)
    (ht : ∀ a, ⟪N (P z),fderiv ℝ P z a⟫ = 0) (hi : Function.Injective (fderiv ℝ P z)) :
    (∃ U ∈ 𝓝 z, InjOn P U) ∧ ∀ U ∈ 𝓝 z, P '' U ∈ 𝓝[S] (P z) := by
  have hs := thicken_smooth (B.smooth (hm z)) hP
  obtain ⟨L,hL⟩ := thicken_iso (B.smooth (hm z)) hP (B.unit (hm z)) ht hi
  let e := hs.toOpenPartialHomeomorph _ hL (by norm_num)
  have he : (z,(0:ℝ)) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hL (by norm_num)
  have ht' (w : Chart) : e (w,0) = P w := thicken_zero N P _
  constructor
  · have hc : ContinuousAt (fun w : Chart => (w,(0:ℝ))) z :=
      continuousAt_id.prodMk_nhds continuousAt_const
    refine ⟨_,hc.preimage_mem_nhds (e.open_source.mem_nhds he),?_⟩
    intro a ha b hb hab
    exact congrArg Prod.fst (e.injOn (show (a,0) ∈ e.source from ha)
      (show (b,0) ∈ e.source from hb) (by rw [ht',ht',hab]))
  intro U hU
  obtain ⟨K,hK⟩ := B.bounds
  have hV : {q : Chart × ℝ | q.1 ∈ U ∧ K * |q.2| < 1} ∈ 𝓝 (z,0) :=
    inter_mem (continuousAt_fst.preimage_mem_nhds hU)
      ((continuousAt_const.mul continuousAt_snd.abs).eventually
        (gt_mem_nhds (show K * |(0:ℝ)| < 1 by simp)))
  rw [← ht' z]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.image_mem_nhds he hV),self_mem_nhdsWithin] with x h hx
  obtain ⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩ := h
  have ht₀ := short_normal hK (hm a) (t := t) ht hx
  exact ⟨a,ha,by rw [ht₀,ht']⟩

namespace Development

variable (D : Development C f u S) (H : FlatPotential C f S u)
  (hp : p ∈ flags S g f)
include H hp

theorem open_chart (z : Chart) :
    (∃ U ∈ 𝓝 z, InjOn (D.chart p) U) ∧
    ∀ U ∈ 𝓝 z, D.chart p '' U ∈ 𝓝[S] (D.chart p z) :=
  chart_lift H.toEmbedded (D.chart_smooth hp) (D.chart_mem hp) (D.tangent hp z)
    (D.immersion hp z)

end Development

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
