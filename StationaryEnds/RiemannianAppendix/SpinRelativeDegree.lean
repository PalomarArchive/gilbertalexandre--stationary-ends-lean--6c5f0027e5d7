module

public import StationaryEnds.RiemannianAppendix.SpinForm
public import StationaryEnds.RiemannianAppendix.SpinCylinder

/-!
# Relative degree after capping a boundary with two cylinders
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

open Surface FacePatch
open Degree hiding triple

private theorem rank_one_zero (d q v : Quat) (a b : ℝ) :
    jac3 d q (a • v) (b • v) = 0 := by
  simp [jac3,Degree.triple]
  ring

theorem capFlux_rank_one (d : Quat) (b : ℝ → ℝ)
    {γ : ℝ → Quat} {L : Plane → ℝ} (hγ : Differentiable ℝ γ) (hL : Differentiable ℝ L) :
    capFlux d b (γ ∘ L) = 0 := by
  unfold capFlux
  have h (z : Plane) (v : Plane) :
      fderiv ℝ (γ ∘ L) z v = fderiv ℝ L z v • fderiv ℝ γ (L z) 1 := by
    rw [fderiv_comp z (hγ _) (hL _),ContinuousLinearMap.comp_apply,← map_smul,smul_eq_mul,mul_one]
  simp [h,rank_one_zero]

variable {F : ℝ × Plane → Quat}

theorem CylinderMap.cont (hF : CylinderMap F) (x : E3) (hx : x ∈ cube) :
    ContDiffAt ℝ 1 (F ∘ splitL) x ∧ unit ((F ∘ splitL) x) :=
  ⟨(cylinder_cont hF.1 hx.1).of_le (by simp),hF.2.1 _ hx.1 _⟩

theorem CylinderMap.flux (hF : CylinderMap F) (d : Quat) (b : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ z in square, form3 d b (F ∘ splitL) (Stokes.join t z) (ev 1) (ev 2)) =
      capFlux d b (fun z => F (t,z)) := by
  have he : (fun z => F (t,z)) = (F ∘ splitL) ∘ Stokes.join t := by
    funext z
    simp [Stokes.split_join]
  rw [he]
  unfold capFlux
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  have hd := (hF.cont _ (join_mem_cube ht hz)).1.differentiableAt one_ne_zero
  rw [fderiv_comp z hd ((Stokes.join_smooth t).differentiable (by simp) _)]
  simp only [ContinuousLinearMap.comp_apply,Stokes.join_deriv,ev_join₁,ev_join₂]
  rfl

theorem CylinderMap.scalar (hF : CylinderMap F) {d : Quat} (hd : unit d)
    {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) :
    (∫ x in cube, multiplier 3 b (height3 d ((F ∘ splitL) x)) * chartJac3 (F ∘ splitL) x) =
      capFlux d b (fun z => F (1,z)) - capFlux d b (fun z => F (0,z)) := by
  exact (torus_cylinder_stokes hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 hd hb).trans
    (congrArg₂ (· - ·) (hF.flux _ _ (right_mem_Icc.mpr zero_le_one))
      (hF.flux _ _ (left_mem_Icc.mpr zero_le_one)))

variable {ι : Type} [Fintype ι] {S : Set E3} {Y : ι → Plane → E3} {sign : ι → ℤ}

/-- The cylinder at each boundary component carries its induced sign.
The two intermediate caps cancel, and the final map has rank at most one. -/
theorem BoundaryStokes.relative_degree (h : BoundaryStokes S Y sign)
    (hS : IsCompact S) (hf : volume (frontier S) = 0)
    (hy : ∀ i z, Y i z ∈ S) (hY : ∀ i, Differentiable ℝ (Y i))
    {U : E3 → Quat} (hU : ∀ x ∈ S, ContDiffAt ℝ 2 U x)
    (hu : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, unit (U y))
    {F G : ι → ℝ × Plane → Quat} {γ : ℝ → Quat} {L : ι → Plane → ℝ}
    (hF : ∀ i, CylinderMap (F i)) (hG : ∀ i, CylinderMap (G i))
    (h₀ : ∀ i z, F i (0,z) = U (Y i z))
    (h₁ : ∀ i z, F i (1,z) = G i (0,z))
    (h₂ : ∀ i z, G i (1,z) = γ (L i z))
    (hγ : Differentiable ℝ γ) (hL : ∀ i, Differentiable ℝ (L i)) :
    ∃ l : ℤ, (∫ x in S, chartJac3 U x) +
      ∑ i, (sign i:ℝ) * ((∫ x in cube, chartJac3 (F i ∘ splitL) x) +
        ∫ x in cube, chartJac3 (G i ∘ splitL) x) = (l:ℝ) * (2*π^2) := by
  let D : Option (ι ⊕ ι) → Set E3
    | none => S
    | some _ => cube
  let T : Option (ι ⊕ ι) → E3 → Quat
    | none => U
    | some (.inl i) => F i ∘ splitL
    | some (.inr i) => G i ∘ splitL
  let A : Option (ι ⊕ ι) → ℤ
    | none => 1
    | some (.inl i) => sign i
    | some (.inr i) => sign i
  have hc : ∀ i, IsCompact (D i)
    | none => hS
    | some _ => cube_compact
  have hn : ∀ i, volume (frontier (D i)) = 0
    | none => hf
    | some _ => cube_frontier
  have hd : ∀ i, ∀ x ∈ D i, ContDiffAt ℝ 1 (T i) x ∧ unit (T i x)
    | none, x, hx => ⟨(hU x hx).of_le (by simp),(hu x hx).self_of_nhds⟩
    | some (.inl i), _, hx => (hF i).cont _ hx
    | some (.inr i), _, hx => (hG i).cont _ hx
  have hs (d : Quat) (hd : unit d) (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) :
      (∑ i, (A i : ℝ) *
        ∫ x in D i, multiplier 3 b (height3 d (T i x)) * chartJac3 (T i) x) = 0 := by
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    simp only [A,T,D,Int.cast_one,one_mul,h.scalar hS.measurableSet hy hY hU hu hd hb,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have hz₀ : (fun z => F i (0,z)) = U ∘ Y i := funext (h₀ i)
    have hz₁ : (fun z => F i (1,z)) = fun z => G i (0,z) := funext (h₁ i)
    have hz₂ : (fun z => G i (1,z)) = γ ∘ L i := funext (h₂ i)
    rw [(hF i).scalar hd hb,(hG i).scalar hd hb,hz₀,hz₁,hz₂,capFlux_rank_one _ _ hγ (hL i)]
    ring
  obtain ⟨l,hq⟩ := degree3 A hc hn hd hs
  refine ⟨l,?_⟩
  rw [Fintype.sum_option,Fintype.sum_sum_type] at hq
  simpa only [A,T,D,Int.cast_one,one_mul,← Finset.sum_add_distrib,← mul_add] using hq

end StationaryEnds.RiemannianAppendix.Cut.Spin
