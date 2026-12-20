module

public import StationaryEnds.RiemannianAppendix.PrimitiveParameter

/-!
# The return map on the universal cover

A unit transverse translation determines a twice differentiable
diffeomorphism of the parameter line commuting with integer
translations. Its derivative is everywhere positive, by the mean
value theorem and the nonvanishing derivative of a diffeomorphism.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Primitive

theorem positive_return {m n : ℝ → ℝ} (hm : ContDiff ℝ 2 m) (hn : ContDiff ℝ 2 n)
    (he : ∀ t, n (m t) = t) (hp : ∀ t, m (t+1) = m t + 1) :
    ∀ t, 0 < deriv m t := by
  have hd := hm.differentiable (by simp)
  have hne (s : ℝ) : deriv m s ≠ 0 := by
    intro hz
    have hv := deriv_comp s (hn.differentiable (by simp) (m s)) (hd s)
    rw [show n ∘ m = id from funext he,deriv_id,hz,mul_zero] at hv
    exact one_ne_zero hv
  obtain ⟨v,_,hv⟩ := exists_deriv_eq_slope m zero_lt_one hm.continuous.continuousOn
    hd.differentiableOn
  have hv' : deriv m v = 1 := by
    rw [hv,show m 1 = m 0 + 1 by simpa using hp 0]
    ring
  have hc := hm.continuous_deriv (by norm_num)
  intro t
  by_contra! ht
  obtain ⟨s,hs⟩ := intermediate_value_univ t v hc (show 0 ∈ Icc (deriv m t) (deriv m v) from
    ⟨ht,by rw [hv']; exact zero_le_one⟩)
  exact hne s hs

variable {F : Plane → ℝ} {B : Frame F}

structure Cylinder (F : Plane → ℝ) (B : Frame F) where
  P : Plane → Plane
  smooth : ContDiff ℝ 2 P
  regular : ∀ z, Function.Injective (fderiv ℝ P z)
  bijective : Function.Bijective P
  phase : ∀ z, F (P z) = z.1
  vertical : ∀ s t, P (s,t+1) = P (s,t) + B.k
  M : ℝ → ℝ
  M_smooth : ContDiff ℝ 2 M
  M_pos : ∀ t, 0 < deriv M t
  M_period : ∀ t, M (t+1) = M t + 1
  horizontal : ∀ s t, P (s+1,M t) = P (s,t) + B.e


theorem cylinder (hF : ContDiff ℝ 2 F) (T : Transport F) (A : Parameter F B) :
    Nonempty (Cylinder F B) := by
  let P := T.strip A.γ
  have hp : Function.Bijective P := T.strip_bijective A.regular A.injective A.onto
  have hs : ContDiff ℝ 2 P := T.strip_smooth A.regular
  have hd : ∀ z, Function.Injective (fderiv ℝ P z) := T.strip_regular hF A.regular
  have hv (s t : ℝ) : P (s,t+1) = P (s,t) + B.k := by
    have he := T.translate B.k 0 B.second (by simp [B.stay]) (A.γ t) s
    change T.G (A.γ (t+1)) s = _
    rw [A.shift]
    rw [add_zero] at he
    exact he
  let Q := (Equiv.ofBijective P hp).symm
  have hl : Function.LeftInverse Q P := (Equiv.ofBijective P hp).left_inv
  have hr : Function.RightInverse Q P := (Equiv.ofBijective P hp).right_inv
  have hQ := inverse_smooth hs hd hl hr
  have hf (x : Plane) : (Q x).1 = F x :=
    (T.first A.γ (Q x)).symm.trans (congrArg F (hr x))
  let M (t) := (Q (A.γ t + B.e)).2
  let N (t) := (Q (P (1,t) - B.e)).2
  have hm : ContDiff ℝ 2 M := (hQ.comp (A.regular.smooth.add contDiff_const)).snd
  have hn : ContDiff ℝ 2 N :=
    (hQ.comp ((hs.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const)).snd
  have he (t) : P (1,M t) = A.γ t + B.e := by
    have hh : Q (A.γ t+B.e) = (1,M t) :=
      Prod.ext (by rw [hf,B.advance,A.regular.level,zero_add]) rfl
    exact (congrArg P hh.symm).trans (hr _)
  have hi (t) : N (M t) = t := by
    unfold N
    rw [he,add_sub_cancel_right,← (T.trace A.regular t)]
    exact congrArg Prod.snd (hl (0,t))
  have ht (t) : M (t+1) = M t + 1 := by
    have hh : P (1,M (t+1)) = P (1,M t + 1) := by rw [hv,he,he,A.shift,add_right_comm]
    exact congrArg Prod.snd (hp.1 hh)
  refine ⟨⟨P,hs,hd,hp,T.first _,hv,M,hm,positive_return hm hn hi ht,ht,?_⟩⟩
  intro s t
  have hh := T.translate B.e 1 B.first B.advance (A.γ t) s
  rw [← he] at hh
  change T.G (T.G (A.γ (M t)) 1) (s+1) = _ at hh
  rw [T.compose] at hh
  exact hh

end Cut.Primitive

end StationaryEnds.RiemannianAppendix
