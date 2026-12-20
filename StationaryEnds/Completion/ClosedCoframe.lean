module

public import StationaryEnds.Completion.GlobalAsymptotics
public import StationaryEnds.ExteriorExact

/-!
# Exactness and regularity of the exterior coframe

The primitive is obtained from exactness on the whole exterior.
Its derivative is eventually invertible, with quantitative bounds on
both singular values arising from the Gram matrix estimate.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



/-- A closed orthonormal coframe up to the indicated metric error.
The derivative can be little-oh of inverse distance without the
coframe admitting any single limiting orientation. -/
structure ClosedCoframe (Q : MetricField) (F : R3 → R3 →L[ℝ] R3) : Prop where
  smooth : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ F x
  closed : ∀ᶠ x in infinity, ∀ u v : R3, fderiv ℝ F x u v = fderiv ℝ F x v u
  bound : ∀ n, Completion.Estimate cartesian n 0 F
  derivative : Tendsto (fun x => ‖x‖ * ‖fderiv ℝ F x‖) infinity (𝓝 0)
  metric : ∀ n i j, Completion.Estimate cartesian n (-(3/2))
    (fun x => ⟪F x (ev i),F x (ev j)⟫ - Q x i j)

variable {Q : MetricField} {F : R3 → R3 →L[ℝ] R3} {Y : R3 → R3}

namespace ClosedCoframe

noncomputable def component (i : Fin 3) : (R3 →L[ℝ] R3) →L[ℝ] R3 →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ R3 R3 ℝ (cproj i)

theorem scalar_primitive (h : ClosedCoframe Q F) (i : Fin 3) :
    ∃ p : R3 → ℝ, ∀ᶠ x in infinity, HasFDerivAt p (component i (F x)) x := by
  obtain ⟨R,hR,hh⟩ := ADM.eventually_iff.mp (h.smooth.and h.closed)
  let β := component i ∘ F
  have hd (x) (hx : R < ‖x‖) :
      HasFDerivAt β ((component i).comp (fderiv ℝ F x)) x :=
    (component i).hasFDerivAt.comp x ((hh x hx).1.differentiableAt (by simp)).hasFDerivAt
  have hb : Exterior.Closed β {x | R < ‖x‖} := by
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,?_⟩
    intro x hx u v
    rw [(hd x hx).fderiv]
    exact congrArg (cproj i) ((hh x hx).2 u v)
  obtain ⟨p,hp⟩ := Exterior.exact_exterior coordMap.symm hR.le hb
  exact ⟨p,(ADM.eventually_gt R).mono fun x hx => hp x hx⟩

theorem primitive (h : ClosedCoframe Q F) :
    ∃ Y : R3 → R3, ∀ᶠ x in infinity, HasFDerivAt Y (F x) x := by
  choose p hp using h.scalar_primitive
  refine ⟨fun x => coordMap (fun i => p i x), ?_⟩
  filter_upwards [eventually_all.mpr hp] with x hx
  have hd := hasFDerivAt_pi.mpr hx
  have he : coordMap.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i => component i (F x))) = F x := by
    ext
    rfl
  exact he ▸ coordMap.toContinuousLinearMap.hasFDerivAt.comp x hd

theorem smooth_primitive (h : ClosedCoframe Q F)
    (hy : ∀ᶠ x in infinity, HasFDerivAt Y (F x) x) :
    ∀ᶠ x in infinity, ContDiffAt ℝ ∞ Y x := by
  filter_upwards [h.smooth,ADM.eventually_local hy] with x hs hx
  rw [contDiffAt_infty]
  intro n
  have hh : ContDiffAt ℝ ((n:WithTop ℕ∞) + 1) Y x :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨F,⟨_,hx,fun _ hh => hh⟩,hs.of_le (by simp)⟩
  exact hh.of_le le_self_add

noncomputable def gram (F : R3 → R3 →L[ℝ] R3) (x : R3) : SpatialForm :=
  ((flatForm ∘L F x).flip ∘L F x).flip

theorem gram_apply (F : R3 → R3 →L[ℝ] R3) (x u v : R3) :
    gram F x u v = ⟪F x u,F x v⟫ := rfl

theorem gram_tendsto (h : ClosedCoframe Q F) (hq : FlatChart Q) :
    Tendsto (gram F) infinity (𝓝 flatForm) := by
  have he (i j : Fin 3) :
      Tendsto (fun x => chartMetric (gram F) x i j) infinity (𝓝 (flatForm (ev i) (ev j))) := by
    rw [flatForm_apply]
    have hg := ((h.metric 0 i j).tendsToZero (by norm_num)).add (hq.tends i j)
    rw [zero_add] at hg
    exact hg.congr fun _ => sub_add_cancel _ _
  have hflat : matBil (Matrix.of fun i j => flatForm (ev i) (ev j)) = flatForm :=
    congrFun (chartMetric_field (fun _ => flatForm)) 0
  rw [← chartMetric_field (gram F), ← hflat]
  unfold physicalForm matBil
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (he i j).smul tendsto_const_nhds

/-- A uniform two-sided singular value bound on a tail. -/
def Regular (A : R3 →L[ℝ] R3) : Prop :=
  ∀ v, (3/4:ℝ) * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ 3/2 * ‖v‖

theorem regular (h : ClosedCoframe Q F) (hq : FlatChart Q) :
    ∀ᶠ x in infinity, Regular (F x) := by
  filter_upwards [(h.gram_tendsto hq).eventually
    (closedBall_mem_nhds _ (show (0:ℝ) < 1/4 by norm_num))] with x hx
  rw [dist_eq_norm] at hx
  intro v
  have hn := ((gram F x - flatForm).le_opNorm₂ v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (norm_nonneg _))
  change ‖⟪F x v,F x v⟫ - ⟪v,v⟫‖ ≤ _ at hn
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_le] at hn
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> nlinarith

namespace Regular

variable {A : R3 →L[ℝ] R3}

theorem injective (h : Regular A) : Function.Injective A := by
  intro x y he
  have hu := (h (x-y)).1
  rw [map_sub,he,sub_self,norm_zero] at hu
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

theorem unit (h : Regular A) : IsUnit A :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨h.injective,(LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp h.injective⟩

theorem left (h : Regular A) (u : R3) : Ring.inverse A (A u) = u :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel A h.unit) u

theorem right (h : Regular A) (u : R3) : A (Ring.inverse A u) = u :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel A h.unit) u

theorem inverse_bounds (h : Regular A) (u : R3) :
    ‖u‖/2 ≤ ‖Ring.inverse A u‖ ∧ ‖Ring.inverse A u‖ ≤ 2 * ‖u‖ := by
  have hh := h (Ring.inverse A u)
  rw [h.right] at hh
  constructor <;> linarith [norm_nonneg u]

theorem inverse_norm (h : Regular A) : ‖Ring.inverse A‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => (h.inverse_bounds u).2

end Regular

theorem estimate_sum {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {p : ℝ} {u : ι → R3 → E}
    (h : ∀ i, Completion.Estimate cartesian n p (u i)) :
    Completion.Estimate cartesian n p (fun x => ∑ i, u i x) := by
  have hs : Completion.Estimate cartesian n p (∑ i, u i) :=
    Finset.sum_induction u (Completion.Estimate cartesian n p)
      (fun _ _ ha hb => ha.add hb) (Completion.Estimate.zero_fun _ _ _) (fun i _ => h i)
  exact hs.congr (Eventually.of_forall fun x => Finset.sum_apply x _ _)

theorem metric_error (h : ClosedCoframe Q F) (n : ℕ) :
    Completion.Estimate cartesian n (-(3/2))
      (fun x => gram F x - physicalForm Q x) := by
  have he : (fun x => gram F x - physicalForm Q x) =
      fun x => matBil (chartMetric (gram F) x - Q x) := by
    funext x
    rw [matBil_sub,← show physicalForm (chartMetric (gram F)) x =
      matBil (chartMetric (gram F) x) from rfl,chartMetric_field]
    rfl
  rw [he]
  unfold matBil
  apply estimate_sum
  intro i
  apply estimate_sum
  intro j
  exact (h.metric n i j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (eij i j))

end ClosedCoframe

noncomputable def changedMetric (Q : MetricField) (e : OpenPartialHomeomorph R3 R3) :
    MetricField := chartMetric (pullForm (physicalForm Q) e.symm)

/-- A smooth diffeomorphism of cofinal exterior neighborhoods with Cartesian
metric estimates of order three halves at every derivative order. -/
structure ImprovedExterior (Q : MetricField) (e : OpenPartialHomeomorph R3 R3) : Prop where
  source : ∀ᶠ x in infinity, x ∈ e.source
  target : ∀ᶠ y in infinity, y ∈ e.target
  forward : Tendsto e infinity infinity
  backward : Tendsto e.symm infinity infinity
  smooth : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ e x
  smooth_inv : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ e.symm y
  lower : ∀ᶠ y in infinity, ‖y‖/2 ≤ ‖e.symm y‖
  symmetric : ∀ᶠ y in infinity, (changedMetric Q e y)ᵀ = changedMetric Q e y
  regular : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun z => changedMetric Q e z i j) y
  metric : ∀ n i j, Completion.Estimate cartesian n (-(3/2))
    (fun y => changedMetric Q e y i j - (1:Mat3) i j)

end StationaryEnds.Completion.Coupled.Ernst
