module

public import StationaryEnds.RiemannianAppendix.BlowdownTransverse

/-!
# Shape operator of the limiting angular leaves

In radial coordinates two terms of the Koszul formula vanish. This
identifies the transverse first variation with twice the symmetric
shape form and shows that the radial coordinate lines are geodesics.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection

namespace Chart

variable {H : E3 → Bil3} {t : ℝ} {x : E3}

structure Radial (H : E3 → Bil3) (t : ℝ) (x : E3) : Prop where
  scale : 0 < t
  smooth : ContDiffAt ℝ ∞ H x
  pos : ∀ v, v ≠ 0 → 0 < H x v v
  symmetric : ∀ᶠ z in 𝓝 x, ∀ a b, H z a b = H z b a
  radial : ∀ᶠ z in 𝓝 x, ∀ v, H z (base 0) v = t^2 * dual 0 v

def shape (H : E3 → Bil3) (x : E3) := MetricConnection.christoffel H x (base 0)

namespace Radial

variable (h : Radial H t x)

include h

lemma deriv (a b c : E3) : HasDerivAt (fun s : ℝ => H (x + s • a) b c)
    (fderiv ℝ H x a b c) 0 := by
  have hd := along_at (h.smooth.differentiableAt (by simp)) a
  simpa using (hd.clm_apply (hasDerivAt_const _ b)).clm_apply (hasDerivAt_const _ c)

omit h in
lemma line (x a : E3) : Tendsto (fun s : ℝ => x + s • a) (𝓝 (0:ℝ)) (𝓝 x) := by
  have hc : Continuous (fun s : ℝ => x + s • a) := by fun_prop
  simpa only [zero_smul,add_zero] using hc.tendsto 0

lemma deriv_symm (a b c : E3) : fderiv ℝ H x a b c = fderiv ℝ H x a c b :=
  (h.deriv a b c).unique ((h.deriv a c b).congr_of_eventuallyEq
    (((line x a).eventually h.symmetric).mono fun _ hs => hs b c))

lemma radial_const (a b : E3) : fderiv ℝ H x a (base 0) b = 0 :=
  (h.deriv a (base 0) b).unique ((hasDerivAt_const (0:ℝ) (t^2 * dual 0 b)).congr_of_eventuallyEq
    (((line x a).eventually h.radial).mono fun _ hs => hs b))

lemma radial_const' (a b : E3) : fderiv ℝ H x a b (base 0) = 0 :=
  (h.deriv_symm a b (base 0)).trans (h.radial_const _ _)

lemma ext {a b : E3} (he : ∀ c, H x a c = H x b c) : a = b := by
  apply (nondegenerate h.pos).injective
  exact ContinuousLinearMap.ext he

lemma torsion (a b : E3) :
    MetricConnection.christoffel H x a b = MetricConnection.christoffel H x b a := by
  apply h.ext
  intro c
  linarith [koszul h.pos a b c,koszul h.pos b a c,h.deriv_symm c a b]

lemma evolution (a b : E3) :
    fderiv ℝ H x (base 0) a b = 2 * H x (shape H x a) b := by
  have hh := koszul h.pos (base 0) a b
  rw [h.radial_const,h.radial_const,add_zero,sub_zero] at hh
  exact hh.symm

lemma adjoint (a b : E3) : H x (shape H x a) b = H x a (shape H x b) := by
  rw [h.symmetric.self_of_nhds a]
  linarith [h.evolution a b,h.evolution b a,h.deriv_symm (base 0) a b]

lemma geodesic : shape H x (base 0) = 0 := by
  apply h.ext
  intro c
  rw [map_zero,zero_apply]
  linarith [h.evolution (base 0) c,h.radial_const (base 0) c]

lemma transverse_shape (v : E3) : dual 0 (shape H x v) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.scale.ne')
  rw [← h.radial.self_of_nhds,h.symmetric.self_of_nhds,h.adjoint,h.geodesic,map_zero,mul_zero]

end Radial

def Q (H : E3 → Bil3) (x : E3) (i j : Fin 3) := H x (base i) (base j)
def P (H : E3 → Bil3) (x : E3) (i j : Fin 3) := dual i (shape H x (base j))

namespace Radial

variable (h : Radial H t x)
include h

lemma expand_shape (j : Fin 3) :
    shape H x (base j) = P H x 1 j • base 1 + P H x 2 j • base 2 := by
  have he := expand (shape H x (base j))
  rw [Fin.sum_univ_three,h.transverse_shape,zero_smul,zero_add] at he
  exact he.symm

lemma entry (i j : Fin 3) :
    fderiv ℝ H x (base 0) (base i) (base j) =
      2 * (Q H x i 1 * P H x 1 j + Q H x i 2 * P H x 2 j) := by
  rw [h.evolution,h.adjoint,h.expand_shape]
  simp only [map_add,map_smul,smul_eq_mul,Q]
  ring

lemma relation : Q H x 1 1 * P H x 1 2 + Q H x 1 2 * P H x 2 2 =
    Q H x 1 2 * P H x 1 1 + Q H x 2 2 * P H x 2 1 := by
  have hs : Q H x 2 1 = Q H x 1 2 := h.symmetric.self_of_nhds _ _
  have he := h.entry 2 1
  rw [hs] at he
  linarith [h.entry 1 2,h.deriv_symm (base 0) (base 1) (base 2)]

lemma minor_deriv :
    HasDerivAt (fun u : ℝ => minor (H (x + u • base 0)))
      (2 * (P H x 1 1 + P H x 2 2) * minor (H x)) 0 := by
  have hh (i j) := h.deriv (base 0) (base i) (base j)
  have he := ((hh 1 1).mul (hh 2 2)).sub ((hh 1 2).pow 2)
  simp only [zero_smul,add_zero,h.entry] at he
  have hs : Q H x 2 1 = Q H x 1 2 := h.symmetric.self_of_nhds _ _
  rw [hs] at he
  refine he.congr_deriv ?_
  have hr := h.relation
  unfold minor
  unfold Q at *
  linear_combination -2 * H x (base 1) (base 2) * hr

end Radial

end Chart

open Chart

variable {X Y : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {e : Plane → Y}
  {t : ℝ} {H : E3 → Bil3}

theorem Slice.radial (A : Slice Φ o g S U e t H) (C : MetricConnection g)
    (ht : 0 < t) (hS : Tendsto S atTop atTop) :
    ∀ᶠ x in 𝓝 (0:E3), Radial H t x := by
  obtain ⟨R,c,B,_,hb⟩ := A.param.bounds C.smooth hS A.pos
  filter_upwards [A.smooth C.smooth,(A.symmetric C).eventually_nhds,
    (A.pairing C).eventually_nhds,closedBall_mem_nhds (0:E3) hb.radius] with x hh hs hr hx
  refine ⟨ht,hh,fun v hv => ?_,hs,hr⟩
  exact lt_of_lt_of_le (mul_pos (pow_pos hb.coefficient 2)
    (pow_pos (norm_pos_iff.mpr hv) 2)) (hb.lower x hx v)

end StationaryEnds.RiemannianAppendix.Blowdown
