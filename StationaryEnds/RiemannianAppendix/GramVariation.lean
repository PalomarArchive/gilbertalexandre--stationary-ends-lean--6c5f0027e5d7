module

public import StationaryEnds.RiemannianAppendix.EndpointJacobi
public import StationaryEnds.RiemannianAppendix.GramDeterminant

/-!
# Jacobi fields saturating the Euclidean volume law

In an orthonormal initial frame, the second derivative of the Gram
determinant measures the squared deviation of the initial derivative
from the identity together with the Ricci term.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology Metric MeasureTheory Blowdown TwoDerivatives
open scoped ContDiff RealInnerProductSpace

variable {g : E3 → Bil3} {C : MetricConnection g}

def gramSecond (C : MetricConnection g) (x v a b h k : E3) :=
  -g x (C.curvature x a v v) b + g x h k +
    (g x h k - g x a (C.curvature x b v v))

theorem Jacobi.pairing {q u Y Z U V : ℝ → E3} (h : C.Jacobi q u Y Z)
    (k : C.Jacobi q u U V) (hq : ∀ t, HasDerivAt q (u t) t) :
    TwoDerivatives (fun t => g (q t) (Y t) (U t)) (g (q 0) (Y 0) (U 0))
      (g (q 0) (Z 0) (U 0) + g (q 0) (Y 0) (V 0))
      (C.gramSecond (q 0) (u 0) (Y 0) (U 0) (Z 0) (V 0)) := by
  refine ⟨rfl,fun t => g (q t) (Z t) (U t) + g (q t) (Y t) (V t),fun t => ?_,rfl,?_⟩
  · simpa only [sub_add_cancel] using C.product_rule (hq t) (h.first t) (k.first t)
  have hd := (C.product_rule (hq 0) (h.second 0) (k.first 0)).fun_add
    (C.product_rule (hq 0) (h.first 0) (k.second 0))
  simp only [sub_add_cancel] at hd
  simpa only [gramSecond,map_neg,neg_apply,sub_eq_add_neg] using hd

variable {W T : Frame} {x v : E3}

private theorem trace_square (C : MetricConnection g)
    (hw : OrthonormalAt (g x) W) (hs : ∀ u z, g x (T u) z = g x (T z) u)
    {H : TwoDerivatives.Mat} (hH : ∀ i j, H i j = 2 * g x (T (W (axes i))) (W (axes j))) :
    (H * H).trace = 4 * ∑ i, g x (T (W (axes i))) (T (W (axes i))) := by
  rw [Matrix.trace,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let a := T (W (axes i))
  have hp : (∑ j, g x (W (axes j)) a * g x a (W (axes j))) = g x a a := by
    simpa only [map_sum,map_smul,smul_eq_mul] using
      congrArg (g x a) (frame_resolution hw a)
  rw [Matrix.diag_apply,Matrix.mul_apply,←hp,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hH,hH,hs (W (axes j)),C.symm _ (W (axes j)) a]
  unfold a
  ring

private theorem trace_second (C : MetricConnection g) (hw : OrthonormalAt (g x) W)
    {D : TwoDerivatives.Mat} (hD : ∀ i, D i i = C.gramSecond x v (W (axes i)) (W (axes i))
      (T (W (axes i))) (T (W (axes i)))) :
    D.trace = 2 * ∑ i, g x (T (W (axes i))) (T (W (axes i))) - 2 * C.ricci x v := by
  rw [Matrix.trace,C.ricci_frame x v hw,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply,hD,gramSecond,C.symm x (W (axes i))]
  ring

private theorem identity_of_squares (C : MetricConnection g)
    (hw : OrthonormalAt (g x) W) (T : Frame)
    (he : (∑ i, g x (T (W (axes i))) (T (W (axes i)))) ≤ 3)
    (ht : (∑ i, g x (T (W (axes i))) (W (axes i))) = 3) (z : E3) : T z = z := by
  let a (i : Fin 3) := T (W (axes i)) - W (axes i)
  have h₀ (i) : 0 ≤ g x (a i) (a i) := by
    by_cases hz : a i = 0
    · simp [hz]
    exact (C.pos x _ hz).le
  have heq : (∑ i, g x (a i) (a i)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg (fun i _ => h₀ i))
    have h₁ (i : Fin 3) : g x (a i) (a i) =
        g x (T (W (axes i))) (T (W (axes i))) - 2*g x (T (W (axes i))) (W (axes i)) + 1 := by
      simp only [a,map_sub,sub_apply,C.symm x (W (axes i)) (T (W (axes i))),
        frame_pairing hw,axes_inner,ite_true]
      ring
    simp only [h₁,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ht,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith
  have he' (i : Fin 3) : T (W (axes i)) = W (axes i) := by
    apply sub_eq_zero.mp
    by_contra hn
    exact (C.pos x _ hn).ne' ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₀ i)).mp heq i
      (Finset.mem_univ _))
  conv_lhs => rw [←frame_resolution hw z]
  simp only [map_sum,map_smul,he']
  exact frame_resolution hw z

theorem gram_rigidity (C : MetricConnection g)
    (hw : OrthonormalAt (g x) W) (hs : ∀ u z, g x (T u) z = g x (T z) u)
    (hr : 0 ≤ C.ricci x v) {M : ℝ → TwoDerivatives.Mat}
    (h : ∀ i j, TwoDerivatives (fun t => M t i j) ((1:TwoDerivatives.Mat) i j)
      (2 * g x (T (W (axes i))) (W (axes j)))
      (C.gramSecond x v (W (axes i)) (W (axes j)) (T (W (axes i))) (T (W (axes j)))))
    (he : ∀ᶠ t in 𝓝[<] (0:ℝ), (M t).det = (1+t)^6) (z : E3) : T z = z := by
  let H := Matrix.of fun i j => 2 * g x (T (W (axes i))) (W (axes j))
  let D := Matrix.of fun i j => C.gramSecond x v (W (axes i)) (W (axes j))
    (T (W (axes i))) (T (W (axes j)))
  obtain ⟨h₁,h₂⟩ := (TwoDerivatives.det (M := M) (H := H) (D := D) h).same_left sixth he
  have h₃ : H.trace = 2 * ∑ i, g x (T (W (axes i))) (W (axes i)) := by
    simp [H,Matrix.trace,Finset.mul_sum]
  rw [h₁,trace_second C hw (v := v) (T := T) (fun _ => rfl),
    trace_square C hw hs (H := H) (fun _ _ => rfl)] at h₂
  exact identity_of_squares C hw T (by linarith) (by linarith) z

end StationaryEnds.RiemannianAppendix.MetricConnection
