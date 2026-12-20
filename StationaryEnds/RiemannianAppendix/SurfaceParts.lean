module

public import StationaryEnds.RiemannianAppendix.SurfaceStokes
public import StationaryEnds.Completion.SurfaceBounds

/-!
# Projection formulas for integration by parts

The test form is the contraction of the Euclidean area form with
the tangential projection of a constant vector. Stokes gives a
first derivative identity and then vanishing total Laplacian.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace

namespace Cut.Surface

variable {S : Set E3} {N : E3 → E3} {x : E3} {f : E3 → ℝ}

def contraction (N : E3 → E3) (f : E3 → ℝ) (v x : E3) : E3 →L[ℝ] ℝ :=
  f x • volumeForm (N x) v

theorem contraction_smooth (hn : ContDiffAt ℝ 1 N x) (hf : ContDiffAt ℝ 1 f x) (v : E3) :
    ContDiffAt ℝ 1 (contraction N f v) x :=
  hf.smul ((volumeForm.contDiff.contDiffAt.comp x hn).clm_apply contDiffAt_const)

theorem contraction_deriv (hn : ContDiffAt ℝ 1 N x) (hf : ContDiffAt ℝ 1 f x)
    (v u w : E3) :
    fderiv ℝ (contraction N f v) x u w =
      fderiv ℝ f x u * triple (N x) v w + f x * triple (fderiv ℝ N x u) v w := by
  have h := volumeForm.hasFDerivAt.comp x ((hn.differentiableAt one_ne_zero).hasFDerivAt)
  have he := (hf.differentiableAt one_ne_zero).hasFDerivAt.smul
    (h.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x))
  change fderiv ℝ (f • fun y => (volumeForm ∘ N) y v) x u w = _
  rw [he.fderiv]
  simp [volumeForm_apply,add_comm]

theorem curl_cross (W : Stokes.Form E3) :
    curl N W x = ∑ i, fderiv ℝ W x (ev i) (cross (N x) (ev i)) := by
  have h (i : Fin 3) : fderiv ℝ W x (ev i) (cross (N x) (ev i)) =
      ∑ j, cross (N x) (ev i) j * fderiv ℝ W x (ev i) (ev j) := by
    rw [← show fderiv ℝ W x (ev i) (∑ j, cross (N x) (ev i) j • ev j) =
      fderiv ℝ W x (ev i) (cross (N x) (ev i)) by rw [ev_sum]]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp only [h,curl,Fin.sum_univ_succ]
  simp [ev,cross]
  ring

theorem triple_pair (a b u v : E3) :
    triple a b (cross u v) = ⟪a,u⟫ * ⟪b,v⟫ - ⟪a,v⟫ * ⟪b,u⟫ := by
  rw [← inner_cross,triple_cross,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem Embedded.trace (B : Embedded S N) (hx : x ∈ S) :
    H N x = ∑ i, ⟪ev i,fderiv ℝ N x (ev i)⟫ := by
  simp only [H,project,map_sub,map_smul,inner_sub_right,real_inner_smul_right,
    ev_left,Finset.sum_sub_distrib,← dot,B.normal_deriv hx,sub_zero]


theorem Embedded.curl_contraction (B : Embedded S N) (hx : x ∈ S)
    (hf : ContDiffAt ℝ 1 f x) (v : E3) :
    curl N (contraction N f v) x =
      fderiv ℝ f x (project N x v) - f x * ⟪v,N x⟫ * H N x := by
  have hn := (B.smooth hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have he (i : Fin 3) : ⟪fderiv ℝ N x (ev i),N x⟫ = 0 := by
    rw [real_inner_comm,B.normal_deriv hx]
  have hl (v : E3) : ∑ i, v i * fderiv ℝ f x (ev i) = fderiv ℝ f x v := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (fderiv ℝ f x) (ev_sum v)
  rw [curl_cross,B.trace hx,project,map_sub,map_smul,smul_eq_mul,← hl v,← hl (N x)]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contraction_deriv hn hf,triple_pair,triple_pair,he,real_inner_self_eq_norm_sq,B.unit hx]
  simp only [ev_left,ev_right]
  ring


variable {σ : Measure S} [IsFiniteMeasure σ] (B : Embedded S N)

include B

theorem Embedded.integrate (hf : ContinuousOn f S) :
    Integrable (fun x : S => f x.val) σ := by
  have := isCompact_iff_compactSpace.mp B.compact
  exact (continuousOn_iff_continuous_domRestrict.mp hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem Embedded.D_continuous (hf : RegularForm S f) (i : Fin 3) :
    ContinuousOn (D N i f) S := by
  intro x hx
  exact ((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply
    (B.project_smooth hx (ev i)).continuousAt |>.continuousWithinAt

theorem Embedded.H_product (hf : ContinuousOn f S) (i : Fin 3) :
    ContinuousOn (fun x => f x * ⟪ev i,N x⟫ * H N x) S := by
  intro x hx
  exact ((hf _ hx).mul ((continuousAt_const (y := ev i)).inner (𝕜 := ℝ)
    (B.smooth hx).continuousAt).continuousWithinAt).mul (B.H_smooth hx).continuousAt.continuousWithinAt

variable (hs : ∀ W : Stokes.Form E3, RegularForm S W →
  (∫ x : S, curl N W x.val ∂σ) = 0)

include hs

theorem Embedded.integral_parts (hf : RegularForm S f) (i : Fin 3) :
    (∫ x : S, D N i f x.val ∂σ) =
      ∫ x : S, f x.val * ⟪ev i,N x.val⟫ * H N x.val ∂σ := by
  have hc : ContinuousOn f S := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  apply sub_eq_zero.mp
  rw [← integral_sub (B.integrate (B.D_continuous hf i)) (B.integrate (B.H_product hc i))]
  refine Eq.trans ?_ (hs (contraction N f (ev i)) ?_)
  · exact integral_congr_ae (Eventually.of_forall fun x =>
      (B.curl_contraction x.property (hf _ x.property) _).symm)
  intro x hx
  exact contraction_smooth ((B.smooth hx).of_le (by simp)) (hf x hx) _


theorem Embedded.integral_laplace (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x) :
    (∫ x : S, laplace N f x.val ∂σ) = 0 := by
  have h (i : Fin 3) : RegularForm S (D N i f) := fun x hx =>
    ((hf x hx).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply
      ((B.project_smooth hx _).of_le (by simp))
  have hr : RegularForm S f := fun x hx => (hf x hx).of_le (by norm_num)
  have he (x : S) : laplace N f x.val = ∑ i, D N i (D N i f) x.val := rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => B.integrate (B.D_continuous (h i) i))]
  simp_rw [fun i => B.integral_parts hs (h i) i]
  rw [← integral_finsetSum _ (fun i _ => B.integrate (B.H_product (B.D_continuous hr i) i))]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  have hh := congrArg (fderiv ℝ f x.val) (project_sum_normal (B.unit x.property))
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
  simp only [D,ev_left,mul_comm _ (N x.val _),hh,zero_mul]
  rfl

end Cut.Surface



namespace Cut.FaceAtlas

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)
variable [ProperSpace X] [PreconnectedSpace X]
include B

theorem balanced : Balanced (face Φ P) (normal (T.pull Φ)) A.euclidean where
  finite := inferInstance
  positive := ENNReal.toReal_pos_iff.mp (A.positive_euclidean B) |>.1
  lap _ hf := (embedded B).integral_laplace (A.stokes B) hf
  parts _ hf := (embedded B).integral_parts (A.stokes B) hf

end Cut.FaceAtlas

end StationaryEnds.RiemannianAppendix
