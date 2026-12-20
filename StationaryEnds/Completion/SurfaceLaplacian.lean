module

public import StationaryEnds.Completion.SurfaceTransfer

/-!
# Laplacians of regularized surface potentials

At positive regularization the two derivatives pass inside the integral.
The transferred first derivative provides continuity of the Laplacian
as regularization tends to zero.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S} {f : Family}
  {T : Tube S N} {t : Time} {x : E3} {V : ℝ → ℝ}

theorem D_congr (T : Tube S N) (B : Embedded S N) {u v : E3 → ℝ} (he : EqOn u v S)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hx : x ∈ S) (i : Fin 3) : D N i u x = D N i v x := by
  have hh : u ∘ T.R =ᶠ[𝓝 x] v ∘ T.R := (T.near x hx).mono fun _ h => he h
  rw [← T.transport B hu hx,← T.transport B hv hx,D,D,hh.fderiv_eq]

theorem Embedded.D_smooth (G : Embedded S N) {u : E3 → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hx : x ∈ S) (i : Fin 3) : ContDiffAt ℝ 1 (D N i u) x :=
  (hu.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply
    ((G.project_smooth hx (ev i)).of_le (by simp))

theorem Mild.D_cont (K : Mild S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (T : Tube S N) (hx : x ∈ S) (h : Density S) (i : Fin 3) :
    Continuous (fun t => D N i (pull T σ f h t) x) := by
  simp only [K.jac_tangent W G T _ hx]
  have hh := (K.derivative_weak G.toEmbedded h).continuous W G
  exact (hh.comp (f := fun t : Time => ((t,⟨x,hx⟩) : Center S))
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

theorem D_add {u v : E3 → ℝ} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (N : E3 → E3) (i : Fin 3) : D N i (fun y => u y + v y) x =
      D N i u x + D N i v x := by
  rw [D,D,D,fderiv_fun_add hu hv,add_apply]

namespace Weight

variable (b : Weight S)

theorem laplace_cont (W : Balanced S N σ) (G : Bounded S N C)
    (T : Tube S N) (hV : ContDiff ℝ ∞ V) (hx : x ∈ S) :
    Continuous (fun t => laplace N (b.field T σ V t) x) := by
  let g := G.toEmbedded
  have hm := T.mem g hx
  have hA (i : Fin 3) := (moved_tame G hV i).mild G
  have hB := potential_mild G hV
  have he (i : Fin 3) (t) :
      D N i (D N i (b.field T σ V t)) x =
        D N i (pull T σ (moved N V i) b.base t) x +
        D N i (pull T σ (potential V) (b.change g i) t) x := by
    have hh : EqOn (D N i (b.field T σ V t)) (b.slope T σ g V i t) S :=
      fun _ hy => b.derivative_eq W G T hV i t hy
    have hs := g.D_smooth (b.field_smooth W G hV t hm) hx i
    have hu := b.slope_smooth W G hV i t hm
    rw [D_congr T g hh (hs.differentiableAt one_ne_zero)
      (hu.differentiableAt one_ne_zero) hx]
    exact D_add (((hA i).pull_smooth W G t hm b.base).differentiableAt one_ne_zero)
      ((hB.pull_smooth W G t hm (b.change g i)).differentiableAt one_ne_zero) _ _
  change Continuous (fun t => ∑ i, D N i (D N i (b.field T σ V t)) x)
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => ((hA i).D_cont W G T hx b.base i).add
    (hB.D_cont W G T hx (b.change g i) i)

end Weight

def firstPart (N : E3 → E3) (V : ℝ → ℝ) (t : Time) (i : Fin 3) : Family :=
  fun _ x y => D N i (fun z => potential V t z y) x

theorem firstPart_tame (G : Bounded S N C) (hV : ContDiff ℝ ∞ V)
    (ht : 0 < t.val) (i : Fin 3) : Tame S N (firstPart N V t i) := by
  apply G.tame
  intro u hu x hx y hy
  have he : together (firstPart N V t i) = fun p : ℝ × E3 × E3 =>
      ((chord p.2.1 p.2.2 + t.val)⁻¹+2*deriv V (chord p.2.1 p.2.2)) *
        ⟪p.2.1-p.2.2,project N p.2.1 (ev i)⟫ := by
    funext p
    exact potential_deriv hV ht _ _ _
  rw [he]
  have dp : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => p.2.1-p.2.2) (u,x,y) := by fun_prop
  have hz := dp.norm_sq ℝ
  have hp := add_pos_of_nonneg_of_pos (chord_nn x y) ht
  have hd := ((deriv_smooth hV).of_le (by simp :
    (1:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hz
  exact (((hz.add contDiffAt_const).inv hp.ne').add (contDiffAt_const.mul hd)).mul
    (dp.inner ℝ (((G.project_smooth hx _).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp
      (f := fun p : ℝ × E3 × E3 => p.2.1) (u,x,y) (by fun_prop)))

theorem Regular.integrable_D (K : Regular S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (ht : 0 < t.val) (hx : x ∈ S) (h : Density S) (i : Fin 3) :
    Integrable (fun y : S => h y * D N i (fun z => f t z y) x) σ := by
  have hi := (K.derivative_weak G.toEmbedded h).integrable W G (t,⟨x,hx⟩)
  apply (hi.apply_continuousLinearMap (ev i)).congr
  refine ae_of_all _ fun y => ?_
  have he := K.joint _ t.property _ hx _ y.property
    (add_pos_of_nonneg_of_pos (chord_nn _ _) ht)
  simp only [derivative,smul_apply,diff_eq he,D,smul_eq_mul]

namespace Weight

variable (b : Weight S)

theorem laplace_positive (W : Balanced S N σ) (G : Bounded S N C)
    (T : Tube S N) (hV : ContDiff ℝ ∞ V) (ht : 0 < t.val) (hx : x ∈ S) :
    laplace N (b.field T σ V t) x =
      ∫ y : S, b.w y * (source t x y - defect N V t x y) ∂σ := by
  let g := G.toEmbedded
  have hm := T.mem g hx
  have hA := potential_mild G hV
  have hB (i) := (firstPart_tame G hV ht i).mild G
  let u := fun (i : Fin 3) (y : S) => b.base y * D N i (fun z => firstPart N V t i t z y) x
  have hi (i) : Integrable (u i) σ :=
    (hB i).integrable_D W G ht hx b.base i
  have he (i) :
      D N i (D N i (b.field T σ V t)) x = ∫ y : S, u i y ∂σ := by
    have hh : EqOn (D N i (b.field T σ V t))
        (pull T σ (firstPart N V t i) b.base t) S := by
      intro z hz
      rw [field,hA.D_positive W G T ht hz b.base,pull,Function.comp_apply,T.retract z hz,layer]
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    have hs := g.D_smooth (b.field_smooth W G hV t hm) hx i
    have hu := (hB i).pull_smooth W G t hm b.base
    rw [D_congr T g hh (hs.differentiableAt one_ne_zero)
      (hu.differentiableAt one_ne_zero) hx]
    exact (hB i).D_positive W G T ht hx b.base i
  change (∑ i, D N i (D N i (b.field T σ V t)) x) = _
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [u]
  rw [← Finset.mul_sum,← G.laplace_profile hx hV _ ht]
  rfl

end Weight

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
