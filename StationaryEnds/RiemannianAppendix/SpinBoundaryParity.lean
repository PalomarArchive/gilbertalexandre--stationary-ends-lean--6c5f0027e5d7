module

public import StationaryEnds.RiemannianAppendix.SpinBasicSlope

/-!
# Boundary spin parity for a closed one-form
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


variable {ι : Type} [Fintype ι] {S : Set E3} {Y : ι → Plane → E3} {sign : ι → ℤ}
  {A : Stokes.Form E3} {a b : ι → ℤ} {F : ι → Plane → ℝ} {g : ι → E3 → ℝ}

private theorem choose_slope {a b : ℤ} (h : ¬(Even a ∧ Even b)) :
    ∃ s t : ℤ, BasicSlope s t ∧ Even (s-b) ∧ Even (t-a) := by
  by_cases ha : Even a
  · have hb : ¬ Even b := fun h' => h ⟨ha,h'⟩
    exact ⟨1,0,Or.inl ⟨rfl,rfl⟩,by simp [Int.even_sub,hb],by simpa⟩
  by_cases hb : Even b
  · exact ⟨0,1,Or.inr (Or.inl ⟨rfl,rfl⟩),by simpa,by simp [Int.even_sub,ha]⟩
  exact ⟨1,1,Or.inr (Or.inr ⟨rfl,rfl⟩),by simp [Int.even_sub,hb],by simp [Int.even_sub,ha]⟩

theorem BoundaryStokes.spin_period (hs : BoundaryStokes S Y sign)
    (hY : ∀ i, Defining S (Y i) (g i))
    (hA : ∀ x ∈ S, Stokes.ClosedAt A x)
    (hF : ∀ i, PeriodicLift (F i) (a i) (b i))
    (h₁ : ∀ i z v, fderiv ℝ (F i) z v = A (Y i z) (fderiv ℝ (Y i) z v))
    {m : ι} (hm : ¬ Even (sign m)) (he : ∀ i, i ≠ m → Even (a i) ∧ Even (b i))
    (hodd : ¬(Even (a m) ∧ Even (b m)))
    {Z : Plane → E3} (hZ : Reference (Y m) (inward (Y m) (g m)) Z)
    (L : Signs (inward (Y m) (g m)) Z) :
    ¬ Even (b m * L.p + a m * L.r) := by
  obtain ⟨s,t,hst,hs',ht⟩ := choose_slope hodd
  have h := hY m
  obtain ⟨d,hd,hout⟩ := h.exterior
  let v : Plane := ((s:ℝ),(t:ℝ))
  let γ := slopeCurve (Y m) v
  let N := slopeCurve (inward (Y m) (g m)) v
  let p := fun r => γ r - d • N r
  have hp : ContDiff ℝ 2 p :=
    (slopeCurve_smooth h.smooth v).sub ((contDiff_const (c := d)).smul (slopeCurve_smooth h.inward_smooth v))
  have hp' : Function.Periodic p 1 := by
    intro r
    simp only [p,γ,N,v,hst.periodic h.first h.second r,
      hst.periodic h.inward_first h.inward_second r]
  have hpS : ∀ r, p r ∉ S := fun r => hout d ⟨hd,le_rfl⟩ (r • v)
  have hl := link_even hs (fun i => (hY i).smooth) (fun i => (hY i).first)
    (fun i => (hY i).second) (fun i => (hY i).mem) hA hF h₁ hm he hp hp' hpS hs' ht
  have hsep : Separated γ N d := by
    intro u w r hr hzero
    have heq : γ u - r • N u = γ w := by
      rw [← sub_eq_zero]
      exact (show γ u - r • N u - γ w = -(γ w - γ u + r • N u) by abel).trans
        (by rw [hzero,neg_zero])
    exact hout r hr (u • v) (heq.symm ▸ h.mem (w • v))
  have ho := hZ.odd_sign h.smooth h.first h.second h.fibers h.inward_smooth
    h.inward_first h.inward_second L hst hd hsep hl
  simpa only [Int.even_add,Int.even_mul,Int.even_sub.mp hs',Int.even_sub.mp ht] using ho

theorem odd_spin_sum {p r : ι → ℤ} {m : ι} (hm : ¬ Even (sign m))
    (he : ∀ i, i ≠ m → Even (a i) ∧ Even (b i)) (hh : ¬ Even (b m*p m + a m*r m)) :
    ¬ Even (∑ i, sign i * (a i*r i - b i*p i)) := by
  classical
  let H := fun i => sign i * (a i*r i - b i*p i)
  have h₁ : Even (∑ i ∈ Finset.univ.erase m, H i) := by
    refine Finset.even_sum _ fun i hi => ?_
    obtain ⟨ha,hb⟩ := he i (Finset.mem_erase.mp hi).1
    exact ((ha.mul_right _).sub (hb.mul_right _)).mul_left _
  intro hs
  change Even (∑ i, H i) at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hs
  have h₂ := (Int.even_add.mp hs).mpr h₁
  have h₃ := (Int.even_mul.mp h₂).resolve_left hm
  exact hh (Int.even_add.mpr (Int.even_sub.mp h₃).symm)

/-- The integer correction in the angular flux is odd when precisely
one boundary torus has nonzero mod-two periods. -/
theorem BoundaryStokes.spin_sum (hs : BoundaryStokes S Y sign)
    (hY : ∀ i, Defining S (Y i) (g i))
    {θ : E3 → Circle} (hθ : ∀ x ∈ S, Stokes.SmoothAt θ x)
    (hF : ∀ i, PeriodicLift (F i) (a i) (b i))
    (hc : ∀ i z, (F i z : Circle) = θ (Y i z))
    {m : ι} (hm : ¬ Even (sign m)) (he : ∀ i, i ≠ m → Even (a i) ∧ Even (b i))
    (hodd : ¬(Even (a m) ∧ Even (b m)))
    {Z : ι → Plane → E3} (hZ : ∀ i, Reference (Y i) (inward (Y i) (g i)) (Z i))
    (L : ∀ i, Signs (inward (Y i) (g i)) (Z i)) :
    ¬ Even (∑ i, sign i * (a i*(L i).r - b i*(L i).p)) := by
  have h₁ (i : ι) (z v : Plane) :
      fderiv ℝ (F i) z v = Stokes.differential θ (Y i z) (fderiv ℝ (Y i) z v) := by
    have hd := (hθ _ ((hY i).mem z)).pullback (u := Y i) (hY i).smooth.contDiffAt
      (hF i).smooth.continuous.continuousAt (Eventually.of_forall (hc i))
    exact DFunLike.congr_fun hd v
  exact odd_spin_sum (p := fun i => (L i).p) (r := fun i => (L i).r) hm he
    (hs.spin_period hY (fun x hx => (hθ x hx).closedAt) hF h₁ hm he hodd (hZ m) (L m))

end StationaryEnds.RiemannianAppendix.Cut.Spin
