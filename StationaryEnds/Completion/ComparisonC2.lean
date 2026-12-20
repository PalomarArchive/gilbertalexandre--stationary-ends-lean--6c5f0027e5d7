module

public import StationaryEnds.FrameComparison

/-!
# Finite differentiability of the three-dimensional comparison map

The coordinate connection identity first gives the third derivative of a C²
conformal map. The conformal Ricci formula uses only two derivatives of its
multiplier. Its trace then recovers a third derivative of the multiplier,
and the connection identity supplies a fourth derivative of the map.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Matrix ADM
open scoped ContDiff

set_option maxSynthPendingDepth 7

noncomputable section

namespace FiniteScale

variable {n : ℕ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} {c : (Fin n → ℝ) → ℝ}

private theorem phi (hc : ContDiffAt ℝ 2 c x) (hc0 : c x ≠ 0) (l : Fin n) :
    ContDiffAt ℝ 1 (confPhi c l) x :=
  (contDiffAt_pd hc (by norm_num) l).div (contDiffAt_const.mul (hc.of_le (by norm_num)))
    (mul_ne_zero two_ne_zero hc0)

private theorem differentiate (hc : ContDiffAt ℝ 2 c x)
    (hc0 : c x ≠ 0) (a l : Fin n) :
    pd a (confPhi c l) x = (pd a (pd l c) x - 2 * confPhi c l x * pd a c x) / (2 * c x) := by
  have hne : ∀ᶠ y in 𝓝 x, c y ≠ 0 := hc.continuousAt.eventually_ne hc0
  have hev : (fun y => confPhi c l y * (2 * c y)) =ᶠ[𝓝 x] pd l c :=
    hne.mono fun y hy => by simp only [confPhi]; field_simp
  have hcd : DifferentiableAt ℝ c x := hc.differentiableAt (by norm_num)
  have hφd : DifferentiableAt ℝ (confPhi c l) x :=
    (phi hc hc0 l).differentiableAt (by norm_num)
  have h := pd_congr hev a
  rw [pd_mul hφd (hcd.const_mul 2), pd_const_mul hcd] at h
  field_simp
  linarith

private theorem differentiate_symm (hc : ContDiffAt ℝ 2 c x)
    (hc0 : c x ≠ 0) (a l : Fin n) : pd a (confPhi c l) x = pd l (confPhi c a) x := by
  rw [differentiate hc hc0, differentiate hc hc0, pd_comm (hc.of_le (by norm_num)) a l]
  simp only [confPhi]
  field_simp

private theorem ricci_change (h : MetricC3 g gi x) (hc : ContDiffAt ℝ 2 c x) (hc0 : c x ≠ 0) (l j : Fin n) :
    ricci (confMetric c g) (confInv c gi) l j x = ricci g gi l j x -
      ((n : ℝ) - 2) * (pd j (confPhi c l) x - ∑ m, christoffel g gi m j l x * confPhi c m x -
        confPhi c j x * confPhi c l x) -
      ((∑ i, ∑ k, gi x i k * (pd i (confPhi c k) x -
          ∑ m, christoffel g gi m i k x * confPhi c m x)) +
        ((n : ℝ) - 2) * ∑ m, confPhi c m x * (gi x *ᵥ fun l => confPhi c l x) m) * g x j l := by
  have hN := h.metricNear
  have hev : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel (confMetric c g) (confInv c gi) k i j y =
      christoffel g gi k i j y + confB (g y) (gi y) (fun l => confPhi c l y) k i j := by
    filter_upwards [h.eventually, hc.eventually (by simp), hc.continuousAt.eventually_ne hc0]
      with y hy hcy hcy0
    exact fun k i j => christoffel_conf (hcy.differentiableAt (by norm_num)) hcy0
      hy.metricNear.diff hy.metricNear.inv_mul k i j
  have hφd : ∀ l, DifferentiableAt ℝ (confPhi c l) x := fun l =>
    (phi hc hc0 l).differentiableAt (by norm_num)
  have hA : chrArr (confMetric c g) (confInv c gi) x = fun k i j =>
      chrArr g gi x k i j + confB (g x) (gi x) (fun l => confPhi c l x) k i j := by
    funext k i j
    exact hev.self_of_nhds k i j
  have hdA : dchrArr (confMetric c g) (confInv c gi) x = fun a k i j => dchrArr g gi x a k i j +
      confDB (g x) (gi x) (fun b => dMat g b x) (fun b => dMat gi b x) (fun l => confPhi c l x)
        (fun b l => pd b (confPhi c l) x) a k i j := by
    funext a k i j
    have hk : christoffel (confMetric c g) (confInv c gi) k i j =ᶠ[𝓝 x] fun y =>
        christoffel g gi k i j y + confB (g y) (gi y) (fun l => confPhi c l y) k i j :=
      hev.mono fun y hy => hy k i j
    simp only [dchrArr]
    rw [pd_congr hk a, pd_add (h.diff_christoffel k i j) (h.diff_confB hφd k i j),
      h.pd_confB hφd]
  rw [ricci_eq_ricAt, hA, hdA, ricAt_conf h.chrArr_symm (dchrArr g gi x) hN.symm_at
    hN.inv.self_of_nhds hN.dMat_symm h.compat h.dMat_inv_conn _ (differentiate_symm hc hc0)]
  rfl

end FiniteScale

variable {q qi q' qi' : Coefficients} {F G : Coord → Coord} {c Ω Ω' : Coord → ℝ} {x : Coord}

private theorem scale_c2 (hq : MetricC3 q qi x) (hq' : MetricC3 q' qi' (F x))
    (hF : ContDiffAt ℝ 3 F x) (hc : ContDiffAt ℝ 2 c x) (hn : c x ≠ 0)
    (hp : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) (j i : Fin 3) :
    pd i (confPhi c j) x = scaleRHS q qi q' qi' F c j i x := by
  have hi := conformal_inverse hq.metricNear hc.continuousAt hn hp
  have hd : ∀ p r, DifferentiableAt ℝ (fun z => confInv c qi z p r) x :=
    fun p r => ((hc.differentiableAt (by norm_num)).inv hn).mul (hq.metricNear.diffInv p r)
  let B (a b : Fin 3) := pd a (confPhi c b) x -
    ∑ m, christoffel q qi m a b x * confPhi c m x
  let T := ∑ a, ∑ b, qi x a b * B a b
  have hA : ∀ a b, scaleTensor q qi q' qi' F c a b x = B a b + T * q x a b := by
    intro a b
    unfold scaleTensor
    rw [← ricci_pull hq' hF hd hi, ricci_congr hp (Filter.EventuallyEq.refl _ _),
      FiniteScale.ricci_change hq hc hn]
    change ricci q qi b a x - (ricci q qi b a x -
      ((3 : ℕ) - (2 : ℝ)) * (B a b - confPhi c a x * confPhi c b x) -
      (T + ((3 : ℕ) - (2 : ℝ)) *
        ∑ m, confPhi c m x * (qi x *ᵥ fun l => confPhi c l x) m) * q x a b) +
        confPhi c a x * confPhi c b x -
        (∑ m, confPhi c m x * (qi x *ᵥ fun l => confPhi c l x) m) * q x a b = _
    push_cast
    ring
  have htr : (∑ a, ∑ b, qi x a b * scaleTensor q qi q' qi' F c a b x) / 4 = T := by
    simp only [hA, mul_add, Finset.sum_add_distrib, mul_left_comm (qi x _ _) T,
      ← Finset.mul_sum]
    rw [trace_identity hq.metricNear]
    change (T + T * 3) / 4 = T
    ring
  rw [scaleRHS, htr, hA]
  unfold B
  ring

private theorem gain {f : Coord → ℝ} {n : ℕ}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (ha : ∀ i, ContDiffAt ℝ n (pd i f) x) : ContDiffAt ℝ (↑n + 1) f x := by
  let d := fun y => ∑ i, pd i f y • (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ)
  have hs : ContDiffAt ℝ n d x := ContDiffAt.sum fun i _ => (ha i).smul contDiffAt_const
  have hh : ∀ᶠ y in 𝓝 x, HasFDerivAt f (d y) y := by
    filter_upwards [hd] with y hy
    have he : d y = fderiv ℝ f y := by
      ext v
      rw [fderiv_apply_eq_sum_pd]
      simp [d, mul_comm]
    rw [he]
    exact hy.hasFDerivAt
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨d, ⟨_, hh, fun _ h => h⟩, hs⟩

private theorem gain_map {n : ℕ} (hn : (n : WithTop ℕ∞) ≤ 2)
    (hq : MetricC3 q qi x) (hq' : MetricC3 q' qi' (F x))
    (hf : ContDiffAt ℝ 2 F x) (hF : ContDiffAt ℝ (↑n + 1) F x)
    (hc : ContDiffAt ℝ (↑n + 1) c x) (hz : c x ≠ 0)
    (he : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) :
    ContDiffAt ℝ (↑(n + 1 : ℕ) + 1) F x := by
  have hJ := contDiffAt_jacMat (m := n) hF le_rfl
  have ht : (n : WithTop ℕ∞) ≤ 3 := hn.trans (by norm_num)
  have hP (i) : ContDiffAt ℝ n (confPhi c i) x :=
    (contDiffAt_pd' hc le_rfl i).div
      (contDiffAt_const.mul (hc.of_le (by simp))) (mul_ne_zero two_ne_zero hz)
  have hb (k i j) : ContDiffAt ℝ n
      (fun y => confB (q y) (qi y) (fun l => confPhi c l y) k i j) x := by
    have hδ (a b : Fin 3) : ContDiffAt ℝ n (fun y => if k = a then confPhi c b y else 0) x := by
      by_cases h : k = a
      · simpa [h] using hP b
      · simp only [ite_eq_right h]
        exact contDiffAt_const
    exact ((hδ i j).add (hδ j i)).sub (((hq.smooth i j).of_le ht).mul
      (ContDiffAt.sum (s := Finset.univ) fun l _ => ((hq.smoothInv k l).of_le ht).mul (hP l)))
  have hFF := hf.eventually (by norm_num)
  refine contDiffAt_pi.mpr fun a => gain (hFF.mono fun y h =>
    (contDiffAt_pi.mp h a).differentiableAt (by norm_num)) ?_
  intro j
  change ContDiffAt ℝ (↑(n+1:ℕ)) (fun y => jacMat F y a j) x
  rw [Nat.cast_succ]
  apply gain (hFF.mono fun _ h =>
    (contDiffAt_jacMat h (m := 1) (by norm_num) a j).differentiableAt (by simp))
  intro i
  have heq : pd i (fun y => jacMat F y a j) =ᶠ[𝓝 x] transitionRHS q qi q' qi' F c a j i := by
    filter_upwards [hq.eventually,hf.continuousAt.eventually hq'.eventually,
      hFF,(hc.of_le (show (1 : WithTop ℕ∞) ≤ ↑n + 1 by simp)).eventually (by norm_num),
      hc.continuousAt.eventually_ne hz,he.eventuallyEq_nhds] with y hy hy' h₁ h₂ h₃ h₄
    exact transition_equation hy.metricNear hy'.metricNear h₁
      (h₂.differentiableAt (by simp)) h₃ h₄ a j i
  apply ContDiffAt.congr_of_eventuallyEq _ heq
  exact (ContDiffAt.sum fun k _ => (hJ a k).mul
    (((hq.contDiffAt_christoffel k i j).of_le hn).add (hb k i j))).sub
      (ContDiffAt.sum fun m _ => ContDiffAt.sum fun p _ =>
        ((((hq'.contDiffAt_christoffel a m p).of_le hn).comp x (hf.of_le hn)).mul
          (hJ m i)).mul (hJ p j))

private theorem curvature_one (h : MetricC3 q qi x) (l j : Fin 3) :
    ContDiffAt ℝ 1 (ricci q qi l j) x := by
  have Γ := h.contDiffAt_christoffel
  have G (a b d) := (Γ a b d).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  apply ContDiffAt.sum
  intro k _
  exact (((contDiffAt_pd' (Γ k j l) (by norm_num) k).sub
    (contDiffAt_pd' (Γ k k l) (by norm_num) j)).add
      (ContDiffAt.sum fun m _ => (G k k m).mul (G m j l))).sub
        (ContDiffAt.sum fun m _ => (G k j m).mul (G m k l))

private theorem gain_scale
    (hq : MetricC3 q qi x) (hq' : MetricC3 q' qi' (F x))
    (hF : ContDiffAt ℝ 3 F x) (hc : ContDiffAt ℝ 2 c x) (hz : c x ≠ 0)
    (he : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) :
    ContDiffAt ℝ 3 c x := by
  have hP := FiniteScale.phi hc hz
  have hJ := contDiffAt_jacMat (m := 1) hF (by norm_num)
  have hQ (i j) := (hq.smooth i j).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hI (i j) := (hq.smoothInv i j).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hA (i j) : ContDiffAt ℝ 1 (scaleTensor q qi q' qi' F c i j) x :=
    (((curvature_one hq j i).sub
      (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ((hJ a j).mul (hJ b i)).mul
        ((curvature_one hq' a b).comp x (hF.of_le (by norm_num))))).add
          ((hP i).mul (hP j))).sub
      ((ContDiffAt.sum fun m _ => (hP m).mul
        (ContDiffAt.sum (s := Finset.univ) fun l _ => (hI m l).mul (hP l))).mul (hQ i j))
  have hd := hc.eventually (by norm_num)
  have ht (j) : ContDiffAt ℝ 2 (confPhi c j) x := by
    have hp : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (confPhi c j) y :=
      ((hd.and (hc.continuousAt.eventually_ne hz)).mono fun _ e =>
        (FiniteScale.phi e.1 e.2 j).differentiableAt (by simp))
    suffices ContDiffAt ℝ (↑(1 : ℕ) + 1) (confPhi c j) x by norm_num at this ⊢; exact this
    refine gain hp fun i => ?_
    have heq : pd i (confPhi c j) =ᶠ[𝓝 x] scaleRHS q qi q' qi' F c j i := by
      filter_upwards [hq.eventually,hF.continuousAt.eventually hq'.eventually,
        hF.eventually (by simp),hd,hc.continuousAt.eventually_ne hz,he.eventuallyEq_nhds]
        with y hy hy' h₁ h₂ h₃ h₄
      exact scale_c2 hy hy' h₁ h₂ h₃ h₄ j i
    apply ContDiffAt.congr_of_eventuallyEq _ heq
    exact ((ContDiffAt.sum fun m _ =>
      ((hq.contDiffAt_christoffel m i j).of_le (by norm_num)).mul
        (hP m)).add (hA i j)).sub
          (((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
            (hI a b).mul (hA a b)).div_const _).mul (hQ i j))
  suffices ContDiffAt ℝ (↑(2 : ℕ) + 1) c x by norm_num at this ⊢; exact this
  refine gain (hd.mono fun _ e => e.differentiableAt (by norm_num)) fun i => ?_
  have hp : pd i c =ᶠ[𝓝 x] fun y => confPhi c i y * (2 * c y) :=
    (hc.continuousAt.eventually_ne hz).mono fun y hy =>
      (div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy)).symm
  exact ((ht i).mul (contDiffAt_const.mul hc)).congr_of_eventuallyEq hp

/-- Two derivatives of the map and the multiplier suffice for the
regularity needed in the puncture comparison. -/
theorem conformal_four
    (hq : MetricC3 q qi x) (hq' : MetricC3 q' qi' (F x))
    (hF : ContDiffAt ℝ 2 F x) (hc : ContDiffAt ℝ 2 c x) (hz : c x ≠ 0)
    (he : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) :
    ContDiffAt ℝ 4 F x := by
  have h₃ := gain_map (n := 1) (by norm_num) hq hq' hF
    (by norm_num; exact hF) (by norm_num; exact hc) hz he
  norm_num at h₃
  have hC := gain_scale hq hq' h₃ hc hz he
  have h₄ := gain_map (n := 2) (by norm_num) hq hq' hF
    (by norm_num; exact h₃) (by norm_num; exact hC) hz he
  norm_num at h₄
  exact h₄

theorem regular_left_inverse {m : WithTop ℕ∞}
    (hm : m ≠ 0) (hf : ContDiffAt ℝ m F x)
    (hi : Function.Injective (fderiv ℝ F x)) (hl : G ∘ F =ᶠ[𝓝 x] id) :
    ContDiffAt ℝ m G (F x) := by
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F x).toLinearMap hi).toContinuousLinearEquiv
  have hd : HasFDerivAt F (L : Coord →L[ℝ] Coord) x := (hf.differentiableAt hm).hasFDerivAt
  have h₁ := hf.hasStrictFDerivAt hd hm
  let e := h₁.toOpenPartialHomeomorph F
  have hx : x ∈ e.source := h₁.mem_toOpenPartialHomeomorph_source
  have hy : F x ∈ e.target := e.map_source hx
  have he : e.symm (F x) = x := e.left_inv hx
  have hs : ContDiffAt ℝ m e.symm (F x) :=
    e.contDiffAt_symm hy (he.symm ▸ hd) (he.symm ▸ hf)
  have ht : Tendsto e.symm (𝓝 (F x)) (𝓝 x) := by
    simpa only [he] using hs.continuousAt.tendsto
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually hl,e.open_target.mem_nhds hy] with y hy' h
  have hu : F (e.symm y) = y := e.right_inv h
  change G (F (e.symm y)) = e.symm y at hy'
  rwa [hu] at hy'

theorem conformal_pair_four
    (hq : MetricC3 q qi x) (hq' : MetricC3 q' qi' (F x))
    (hF : ContDiffAt ℝ 2 F x) (hc : ContDiffAt ℝ 2 c x) (hz : c x ≠ 0)
    (he : pullMetric F q' =ᶠ[𝓝 x] confMetric c q)
    (hl : G ∘ F =ᶠ[𝓝 x] id) :
    ContDiffAt ℝ 4 F x ∧ ContDiffAt ℝ 4 G (F x) := by
  have hf := conformal_four hq hq' hF hc hz he
  refine ⟨hf,regular_left_inverse (by norm_num) hf ?_ hl⟩
  have hj := (pullK_mul_jacMat_eventually
    (conformal_inverse hq.metricNear hc.continuousAt hz he)).self_of_nhds
  intro v w h
  rw [← Eikonal.jac_action (hf.differentiableAt (by norm_num)),
    ← Eikonal.jac_action (hf.differentiableAt (by norm_num))] at h
  have hh := congrArg (pullK F q' (confInv c qi) x).mulVec h
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hj,Matrix.one_mulVec,Matrix.one_mulVec] at hh

/-- Only the forward transition needs a differentiability hypothesis.
The other map is a set-theoretic inverse on the punctured end. -/
theorem OrbitIsometry.of_C2
    (a : SmoothChart q qi Ω) (b : SmoothChart q' qi' Ω')
    (hz : F 0 = 0) (hz' : G 0 = 0)
    (hf : Tendsto F (𝓝[≠] 0) (𝓝[≠] 0)) (hg : Tendsto G (𝓝[≠] 0) (𝓝[≠] 0))
    (hl : G ∘ F =ᶠ[𝓝[≠] 0] id) (hr : F ∘ G =ᶠ[𝓝[≠] 0] id)
    (hF : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 2 F x)
    (hm : pullMetric F (physical q' Ω') =ᶠ[𝓝[≠] 0] physical q Ω) :
    OrbitIsometry (physical q Ω) (physical q' Ω') F G := by
  let c := fun x => (Ω' (F x) / Ω x) ^ 2
  have he : pullMetric F q' =ᶠ[𝓝[≠] 0] confMetric c q := by
    filter_upwards [hm,hf.eventually b.punctured] with x hx hx'
    rw [pullMetric, physical, physical, confMetric, confMetric, Matrix.mul_smul,
      Matrix.smul_mul] at hx
    rw [pullMetric, confMetric, show c x = (Ω' (F x) / Ω x)^2 from rfl, div_pow, div_eq_mul_inv,
      ← smul_smul, ← hx,smul_inv_smul₀ (pow_ne_zero _ hx'.ne')]
  have hs : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 4 F x ∧ ContDiffAt ℝ 4 G (F x) := by
    filter_upwards [hF,punctured_local_eq he,punctured_local_eq hl,
        a.metric.metricC3.eventually.filter_mono nhdsWithin_le_nhds,
        hf.eventually (b.metric.metricC3.eventually.filter_mono nhdsWithin_le_nhds),
        (a.regular.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds,
        hf.eventually ((b.regular.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds),
        a.punctured,hf.eventually b.punctured] with x hu h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact conformal_pair_four h₃ h₄ hu (((h₆.comp x hu).div h₅ h₇.ne').pow 2)
      (pow_ne_zero _ (div_pos h₈ h₇).ne') h₁ h₂
  refine ⟨hz,hz',hf,hg,hl,hr,hs.mono fun _ h => h.1,?_,hm⟩
  filter_upwards [hg.eventually hs,hr] with x h hh
  change F (G x) = x at hh
  exact hh ▸ h.2

end

end StationaryEnds.Comparison
