module

public import StationaryEnds.RiemannianAppendix.SpinLinkPeriods

/-!
# Boundary cancellation and self-linking parity
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι] {S : Set E3} {Y : ι → Plane → E3} {sign : ι → ℤ}
  {A B : Stokes.Form E3} {a b c d : ι → ℤ} {F G : ι → Plane → ℝ}

private theorem flux_zero {x : E3} (hA : Stokes.ClosedAt A x) (hB : Stokes.ClosedAt B x)
    (u v w : E3) :
    fderiv ℝ (fun y => Stokes.skew (A y) (B y) v w) x u +
      fderiv ℝ (fun y => Stokes.skew (A y) (B y) w u) x v +
      fderiv ℝ (fun y => Stokes.skew (A y) (B y) u v) x w = 0 := by
  have hd (i j k : E3) :
      fderiv ℝ (fun y => Stokes.skew (A y) (B y) j k) x i =
        Stokes.skew (fderiv ℝ A x i) (B x) j k +
        Stokes.skew (A x) (fderiv ℝ B x i) j k := by
    have he : Stokes.flux (fun _ => 1) A B j k = fun y => Stokes.skew (A y) (B y) j k :=
      funext fun _ => one_mul _
    simpa [he] using Stokes.flux_deriv
      (contDiff_const (c := (1:ℝ))) hA hB i j k
  simp only [hd]
  simp only [Stokes.skew,hA.2 v u,hA.2 w u,hA.2 w v,hB.2 v u,hB.2 w u,hB.2 w v]
  ring

theorem BoundaryStokes.periods (hs : BoundaryStokes S Y sign)
    (hA : ∀ x ∈ S, Stokes.ClosedAt A x) (hB : ∀ x ∈ S, Stokes.ClosedAt B x)
    (hF : ∀ i, PeriodicLift (F i) (a i) (b i))
    (hG : ∀ i, PeriodicLift (G i) (c i) (d i))
    (h₁ : ∀ i z v, fderiv ℝ (F i) z v = A (Y i z) (fderiv ℝ (Y i) z v))
    (h₂ : ∀ i z v, fderiv ℝ (G i) z v = B (Y i z) (fderiv ℝ (Y i) z v)) :
    ∑ i : ι, sign i * (a i * d i - b i * c i) = 0 := by
  let W := fun (x u v : E3) => Stokes.skew (A x) (B x) u v
  have hc (x : E3) (hx : x ∈ S) (u v : E3) : ContDiffAt ℝ 1 (fun y => W y u v) x := by
    have hu (u : E3) := (hA x hx).1.clm_apply (contDiffAt_const (c := u))
    have hv (v : E3) := (hB x hx).1.clm_apply (contDiffAt_const (c := v))
    exact ((hu u).mul (hv v)).sub ((hu v).mul (hv u))
  have hw (x : E3) (_ : x ∈ S) :
      ∃ L : E3 →L[ℝ] E3 →L[ℝ] ℝ, ∀ u v, W x u v = L u v ∧ W x u v = -W x v u := by
    refine ⟨(A x).smulRight (B x) - (B x).smulRight (A x),?_⟩
    intro u v
    simp only [W,Stokes.skew,sub_apply,ContinuousLinearMap.smulRight_apply,smul_apply,
      smul_eq_mul]
    constructor <;> ring
  have H := hs W hc hw
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx =>
    flux_zero (hA x hx) (hB x hx) _ _ _)] at H
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero,H,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,← (hF i).determinant (hG i)]
  apply congrArg ((sign i : ℝ) * ·)
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [wedge,h₁,h₂,W,Stokes.skew]

private theorem even_period {m : ι} (hm : ¬ Even (sign m))
    (he : ∀ i, i ≠ m → Even (a i) ∧ Even (b i))
    (h : ∑ i : ι, sign i * (a i*d i-b i*c i) = 0)
    {s t : ℤ} (hs : Even (s-b m)) (ht : Even (t-a m)) :
    Even (s*c m + t*d m) := by
  classical
  let H := fun i => sign i * (a i*d i-b i*c i)
  have h₁ : Even (∑ i ∈ Finset.univ.erase m, H i) := by
    refine Finset.even_sum _ fun i hi => ?_
    obtain ⟨ha,hb⟩ := he i (Finset.mem_erase.mp hi).1
    exact ((ha.mul_right _).sub (hb.mul_right _)).mul_left _
  have h₂ : Even (H m) := by
    have hh : H m + ∑ i ∈ Finset.univ.erase m, H i = 0 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).trans h
    rw [eq_neg_of_add_eq_zero_left hh]
    exact h₁.neg
  have h₃ := (Int.even_mul.mp h₂).resolve_left hm
  apply Int.even_add.mpr
  rw [Int.even_mul,Int.even_mul,Int.even_sub.mp hs,Int.even_sub.mp ht,
    ← Int.even_mul,← Int.even_mul]
  exact (Int.even_sub.mp h₃).symm

/-- The torus with the only possibly nonzero mod-two periods has even
linking with every exterior curve along each slope reducing to the
kernel of the period homomorphism. -/
theorem link_even (hs : BoundaryStokes S Y sign)
    (hY : ∀ i, ContDiff ℝ 2 (Y i))
    (hY₁ : ∀ i, Function.Periodic (Y i) (1,0))
    (hY₂ : ∀ i, Function.Periodic (Y i) (0,1))
    (hYS : ∀ i z, Y i z ∈ S)
    (hA : ∀ x ∈ S, Stokes.ClosedAt A x)
    (hF : ∀ i, PeriodicLift (F i) (a i) (b i))
    (h₁ : ∀ i z v, fderiv ℝ (F i) z v = A (Y i z) (fderiv ℝ (Y i) z v))
    {m : ι} (hm : ¬ Even (sign m)) (he : ∀ i, i ≠ m → Even (a i) ∧ Even (b i))
    {p : ℝ → E3} (hp : ContDiff ℝ 2 p) (hp' : Function.Periodic p 1)
    (h : ∀ r, p r ∉ S) {s t : ℤ} (hs' : Even (s-b m)) (ht : Even (t-a m)) :
    ∃ l : ℤ, Even l ∧ Link p (fun r => Y m (r • ((s:ℝ),(t:ℝ)))) = 4*π*(l:ℝ) := by
  have hn (x : E3) (hx : x ∈ S) (r : ℝ) : x ≠ p r := fun e => h r (e ▸ hx)
  have hB (x : E3) (hx : x ∈ S) := linkForm_closed hp hp' (hn x hx)
  have hnY (i : ι) (z : Plane) (r : ℝ) : Y i z ≠ p r := hn _ (hYS i z) r
  choose G c d hG hG' using fun i => link_lift hp hp' (hY i) (hY₁ i) (hY₂ i) (hnY i)
  have h₂ (i : ι) (z v : Plane) :
      fderiv ℝ (G i) z v = linkForm p (Y i z) (fderiv ℝ (Y i) z v) :=
    DFunLike.congr_fun (hG' i z).fderiv v
  have hsum := hs.periods hA hB hF hG h₁ h₂
  exact ⟨s*c m+t*d m,even_period hm he hsum hs' ht,
    link_lattice hp (hY m) (hnY m) (hG m) (hG' m) s t⟩

end StationaryEnds.RiemannianAppendix.Cut.Spin
