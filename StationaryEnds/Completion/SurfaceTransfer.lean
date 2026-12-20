module

public import StationaryEnds.Completion.SurfaceLayer

/-!
# Transferring a tangential derivative to the density

Integration by parts expresses each projected derivative of a symmetric
potential as two weak layer integrals. The identity passes to zero
regularization, giving a twice differentiable extension to the normal
neighborhood. Both Euclidean and intrinsic chords use this transfer.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S} {f : Family}
  {T : Tube S N} {t : Time} {x : E3} {V : ℝ → ℝ}

/-- A once differentiable density for the single-layer potential. -/
structure Weight (S : Set E3) where
  w : E3 → ℝ
  smooth : ∀ x ∈ S, ContDiffAt ℝ 1 w x

namespace Weight

variable (b : Weight S)

def base : Density S :=
  ⟨fun y => b.w y,continuous_iff_continuousAt.mpr fun y =>
    (b.smooth _ y.property).continuousAt.comp (x := y) continuousAt_subtype_val⟩

def change (G : Embedded S N) (i : Fin 3) : Density S where
  toFun y := D N i b.w y - b.w y * ⟪ev i,N y⟫ * H N y
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro y
    have hf := b.smooth _ y.property
    have hd : ContinuousAt (D N i b.w) y.val :=
      (hf.continuousAt_fderiv one_ne_zero).clm_apply
        (G.project_smooth y.property (ev i)).continuousAt
    have hm : ContinuousAt (fun z => b.w z * ⟪ev i,N z⟫ * H N z) y.val :=
      (hf.continuousAt.mul (continuousAt_const.inner
        (G.smooth y.property).continuousAt)).mul (G.H_smooth y.property).continuousAt
    exact (hd.sub hm).comp (x := y) continuousAt_subtype_val

theorem integrable (W : Balanced S N σ) (G : Bounded S N C) (hf : Mild S N f)
    (h : Density S) (t : Time) (hx : x ∈ S) :
    Integrable (fun y : S => f t x y * h y) σ :=
  (hf.scalar_weak G.toEmbedded h).integrable W G (t,⟨x,hx⟩)

theorem D_product {f g : E3 → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (N : E3 → E3) (i : Fin 3) :
    D N i (fun z => f z * g z) x = f x * D N i g x + g x * D N i f x := by
  simp only [D,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]

/-- The first derivatives of a symmetric potential transfer to the
density via the sum of the two endpoint derivatives. -/
structure Layer (S : Set E3) (N : E3 → E3) where
  P : Family
  J : Fin 3 → Family
  mild : Mild S N P
  shift : ∀ i, Mild S N (J i)
  swap : ∀ t x y, P t x y = P t y x
  regular : ∀ {t}, 0 < t → ∀ y, ContDiff ℝ ∞ (fun x => P t x y)
  move : ∀ i, ∀ {t}, 0 < t → ∀ x y,
    D N i (fun z => P t z y) x + D N i (fun z => P t x z) y = J i t x y

def euclideanLayer (G : Bounded S N C) (hV : ContDiff ℝ ∞ V) : Layer S N where
  P := potential V
  J := moved N V
  mild := potential_mild G hV
  shift i := (moved_tame G hV i).mild G
  swap := potential_swap V
  regular := potential_smooth hV
  move := potential_move N hV

def layer_field (T : Tube S N) (σ : Measure S) (A : Layer S N) :=
  pull T σ A.P b.base

def layer_slope (T : Tube S N) (σ : Measure S) (G : Embedded S N) (A : Layer S N)
    (i : Fin 3) (t : Time) (x : E3) :=
  pull T σ (A.J i) b.base t x + pull T σ A.P (b.change G i) t x

theorem layer_slope_smooth (W : Balanced S N σ) (G : Bounded S N C) (A : Layer S N)
    (i : Fin 3) (t : Time) (hx : x ∈ T.domain) :
    ContDiffAt ℝ 1 (b.layer_slope T σ G.toEmbedded A i t) x :=
  ((A.shift i).pull_smooth W G t hx b.base).add
    (A.mild.pull_smooth W G t hx (b.change G.toEmbedded i))

theorem layer_derivative_positive (W : Balanced S N σ) (G : Bounded S N C)
    (T : Tube S N) (A : Layer S N) (i : Fin 3) (ht : 0 < t.val) (hx : x ∈ S) :
    D N i (b.layer_field T σ A t) x = b.layer_slope T σ G.toEmbedded A i t x := by
  have := W.finite
  let p : E3 → ℝ := fun y => A.P t x y
  let z := fun y => b.w y * p y
  have hp : ContDiff ℝ ∞ p := by
    have e : p = fun y => A.P t y x := funext (A.swap _ _)
    rw [e]
    exact A.regular ht _
  have hz (y) (hy : y ∈ S) : ContDiffAt ℝ 1 z y :=
    (b.smooth y hy).mul (hp.contDiffAt.of_le (by simp))
  have h₁ : Integrable (fun y : S => D N i z y) σ := by
    apply compact_integrable G.compact
    rw [continuous_iff_continuousAt]
    intro y
    exact (((hz _ y.property).continuousAt_fderiv one_ne_zero).clm_apply
      (G.project_smooth y.property (ev i)).continuousAt).comp (x := y) continuousAt_subtype_val
  have h₂ : Integrable (fun y : S => z y * ⟪ev i,N y⟫ * H N y) σ := by
    apply compact_integrable G.compact
    rw [continuous_iff_continuousAt]
    intro y
    exact (((hz _ y.property).continuousAt.mul (continuousAt_const.inner
      (G.smooth y.property).continuousAt)).mul (G.H_smooth y.property).continuousAt).comp
      (x := y) continuousAt_subtype_val
  have h₃ := integrable W G (A.shift i) b.base t hx
  have h₄ := integrable W G A.mild (b.change G.toEmbedded i) t hx
  have h₅ := W.parts z hz i
  rw [layer_field,A.mild.D_positive W G T ht hx b.base i,layer_slope,pull,pull,
    Function.comp_apply,Function.comp_apply,T.retract x hx,layer,layer]
  symm
  conv_rhs =>
    rw [← add_zero (∫ y : S, b.base y * D N i (fun z => A.P t z y) x ∂σ),
      ← sub_eq_zero.mpr h₅]
  rw [← integral_add h₃ h₄,← integral_sub h₁ h₂]
  have he : (fun y : S => A.J i t x y * b.base y +
      A.P t x y * b.change G.toEmbedded i y) =
      (fun y : S => b.base y * D N i (fun u => A.P t u y) x +
        (D N i z y - z y * ⟪ev i,N y⟫ * H N y)) := by
    funext y
    have hq := D_product ((b.smooth _ y.property).differentiableAt one_ne_zero)
      (hp.differentiable (by simp) y) N i
    rw [← A.move i ht x y]
    change _ + A.P t x y * (D N i b.w y - b.w y * ⟪ev i,N y⟫ * H N y) = _
    unfold z
    rw [hq]
    dsimp only [p,base,ContinuousMap.coe_mk]
    ring
  rw [he]
  apply integral_add
  · exact ((h₃.add h₄).sub (h₁.sub h₂)).congr
      (ae_of_all _ fun y => sub_eq_iff_eq_add.mpr (congrFun he y))
  · exact h₁.sub h₂

theorem layer_slope_cont (W : Balanced S N σ) (G : Bounded S N C) (T : Tube S N)
    (A : Layer S N) (i : Fin 3) (hx : x ∈ S) :
    Continuous (fun t => b.layer_slope T σ G.toEmbedded A i t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hm := T.mem G.toEmbedded hx
  exact (((A.shift i).pull_cont W G b.base hm t).add
    (A.mild.pull_cont W G (b.change G.toEmbedded i) hm t)).comp
      (x := t) (f := fun u => (u,x)) (by fun_prop)

theorem layer_derivative_eq (W : Balanced S N σ) (G : Bounded S N C) (T : Tube S N)
    (A : Layer S N) (i : Fin 3) (t : Time) (hx : x ∈ S) :
    D N i (b.layer_field T σ A t) x = b.layer_slope T σ G.toEmbedded A i t x := by
  rcases t.property.1.eq_or_lt with he|hp
  · obtain rfl : t = start := Subtype.ext he.symm
    have hd : Continuous (fun t => D N i (b.layer_field T σ A t) x) := by
      simp only [layer_field,A.mild.jac_tangent W G T _ hx]
      have hh := (A.mild.derivative_weak G.toEmbedded b.base).continuous W G
      exact (hh.comp (f := fun t : Time => ((t,⟨x,hx⟩) : Center S))
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    exact tendsto_nhds_unique (hd.continuousAt.tendsto.comp step_limit)
      (((b.layer_slope_cont W G T A i hx).continuousAt.tendsto.comp step_limit).congr'
        (Eventually.of_forall fun n => (b.layer_derivative_positive W G T A i
          (t := step n) (show 0 < 1/((n:ℝ)+1) by positivity) hx).symm))
  exact b.layer_derivative_positive W G T A i hp hx

def layer_jacobian (T : Tube S N) (σ : Measure S) (G : Embedded S N) (A : Layer S N)
    (t : Time) (x : E3) : E3 →L[ℝ] ℝ :=
  (∑ i : Fin 3, b.layer_slope T σ G A i t x • EuclideanSpace.proj i).comp (fderiv ℝ T.R x)

theorem layer_field_deriv (W : Balanced S N σ) (G : Bounded S N C)
    (A : Layer S N) (t : Time) (hx : x ∈ T.domain) :
    HasFDerivAt (b.layer_field T σ A t) (b.layer_jacobian T σ G.toEmbedded A t x) x := by
  have hp := A.mild
  apply (hp.pull_deriv W G t hx b.base).congr_fderiv
  ext v
  have he (i) : b.layer_slope T σ G.toEmbedded A i t x =
      jac σ A.P N b.base t (T.R x) (project N (T.R x) (ev i)) := by
    have hz := b.layer_derivative_eq W G T A i t (Tube.range hx)
    rw [layer_field,hp.jac_tangent W G T t (Tube.range hx)] at hz
    rw [hz]
    simp [layer_slope,pull,T.retract _ (Tube.range hx)]
  let v' := fderiv ℝ T.R x v
  have ht : ∑ i, v' i • project N (T.R x) (ev i) = v' := by
    rw [project_sum,project,Tube.tan hx,zero_smul,sub_zero]
  simp only [layer_jacobian,pullDeriv,ContinuousLinearMap.comp_apply,he,FunLike.coe_sum,
    Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  have hh := congrArg (jac σ A.P N b.base t (T.R x)) ht
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  refine hh.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  exact mul_comm _ _

theorem layer_field_smooth (W : Balanced S N σ) (G : Bounded S N C) (A : Layer S N)
    (t : Time) (hx : x ∈ T.domain) :
    ContDiffAt ℝ 2 (b.layer_field T σ A t) x := by
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨b.layer_jacobian T σ G.toEmbedded A t,⟨T.domain,T.domain_open.mem_nhds hx,
      fun _ hy => b.layer_field_deriv W G A t hy⟩,?_⟩
  exact (ContDiffAt.sum fun i _ =>
    (b.layer_slope_smooth W G A i t hx).smul contDiffAt_const).clm_comp
    ((Tube.regular hx).fderiv_right (by norm_num))
def field (T : Tube S N) (σ : Measure S) (V : ℝ → ℝ) :=
  pull T σ (potential V) b.base

def slope (T : Tube S N) (σ : Measure S) (G : Embedded S N) (V : ℝ → ℝ)
    (i : Fin 3) (t : Time) (x : E3) :=
  pull T σ (moved N V i) b.base t x + pull T σ (potential V) (b.change G i) t x

def jacobian (T : Tube S N) (σ : Measure S) (G : Embedded S N) (V : ℝ → ℝ)
    (t : Time) (x : E3) : E3 →L[ℝ] ℝ :=
  (∑ i : Fin 3, b.slope T σ G V i t x • EuclideanSpace.proj i).comp (fderiv ℝ T.R x)

theorem slope_smooth (W : Balanced S N σ) (G : Bounded S N C) (hV : ContDiff ℝ ∞ V)
    (i : Fin 3) (t : Time) (hx : x ∈ T.domain) :
    ContDiffAt ℝ 1 (b.slope T σ G.toEmbedded V i t) x :=
  b.layer_slope_smooth W G (euclideanLayer G hV) i t hx

theorem derivative_positive (W : Balanced S N σ) (G : Bounded S N C)
    (T : Tube S N) (hV : ContDiff ℝ ∞ V) (i : Fin 3) (ht : 0 < t.val) (hx : x ∈ S) :
    D N i (b.field T σ V t) x = b.slope T σ G.toEmbedded V i t x :=
  b.layer_derivative_positive W G T (euclideanLayer G hV) i ht hx

theorem slope_cont (W : Balanced S N σ) (G : Bounded S N C) (T : Tube S N)
    (hV : ContDiff ℝ ∞ V) (i : Fin 3) (hx : x ∈ S) :
    Continuous (fun t => b.slope T σ G.toEmbedded V i t x) :=
  b.layer_slope_cont W G T (euclideanLayer G hV) i hx

theorem derivative_eq (W : Balanced S N σ) (G : Bounded S N C) (T : Tube S N)
    (hV : ContDiff ℝ ∞ V) (i : Fin 3) (t : Time) (hx : x ∈ S) :
    D N i (b.field T σ V t) x = b.slope T σ G.toEmbedded V i t x :=
  b.layer_derivative_eq W G T (euclideanLayer G hV) i t hx

theorem field_deriv (W : Balanced S N σ) (G : Bounded S N C)
    (hV : ContDiff ℝ ∞ V) (t : Time) (hx : x ∈ T.domain) :
    HasFDerivAt (b.field T σ V t) (b.jacobian T σ G.toEmbedded V t x) x :=
  b.layer_field_deriv W G (euclideanLayer G hV) t hx

theorem field_smooth (W : Balanced S N σ) (G : Bounded S N C) (hV : ContDiff ℝ ∞ V)
    (t : Time) (hx : x ∈ T.domain) :
    ContDiffAt ℝ 2 (b.field T σ V t) x :=
  b.layer_field_smooth W G (euclideanLayer G hV) t hx

end Weight

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
