module

public import StationaryEnds.RiemannianAppendix.SpinLinkHomotopy

/-!
# Localization of an offset in the Gauss linking integral
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {γ ν : ℝ → E3} {δ : ℝ → ℝ} {d : ℝ}

private def radius (δ : ℝ → ℝ) (d a t : ℝ) := d * ((1-a) + a * δ t)

private theorem radius_mem (hd : 0 < d) (hδ : ∀ t, δ t ∈ Icc (0:ℝ) 1)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (t : ℝ) : radius δ d a t ∈ Icc (0:ℝ) d := by
  unfold radius
  constructor
  · exact mul_nonneg hd.le (add_nonneg (sub_nonneg.mpr ha.2) (mul_nonneg ha.1 (hδ t).1))
  exact mul_le_of_le_one_right hd.le (by nlinarith [ha.1,(hδ t).2])

private theorem radius_ne (hd : 0 < d) (hδ : ∀ t, δ t ∈ Icc (0:ℝ) 1)
    (hp : Function.Periodic δ 1) (h₀ : δ 0 = 1)
    (hi : ∀ s t, γ s = γ t → ∃ k : ℤ, s-t = k)
    (h : ∀ s t, ∀ r ∈ Ioc 0 d, γ t - γ s + r • ν s ≠ 0)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (s t : ℝ) :
    γ t - γ s + radius δ d a (t-s) • ν s ≠ 0 := by
  have hr := radius_mem hd hδ ha (t-s)
  rcases hr.1.eq_or_lt with he | hpos
  · intro hz
    rw [← he,zero_smul,add_zero] at hz
    obtain ⟨k,hk⟩ := hi _ _ (sub_eq_zero.mp hz)
    have hh : δ (t-s) = 1 := by
      rw [hk]
      simpa [h₀] using hp.int_mul_eq k
    rw [radius,hh] at he
    linarith
  exact h s t _ ⟨hpos,hr.2⟩

theorem link_profile (hγ : ContDiff ℝ 2 γ) (hν : ContDiff ℝ 2 ν)
    (hpγ : Function.Periodic γ 1) (hpν : Function.Periodic ν 1)
    (hd : 0 < d) (hδ : ContDiff ℝ 2 δ) (hpδ : Function.Periodic δ 1)
    (hδ' : ∀ t, δ t ∈ Icc (0:ℝ) 1) (h₀ : δ 0 = 1)
    (hi : ∀ s t, γ s = γ t → ∃ k : ℤ, s-t = k)
    (h : ∀ s t, ∀ r ∈ Ioc 0 d, γ t - γ s + r • ν s ≠ 0) :
    Link (fun s => γ s - d • ν s) γ =
      swept (fun z : Plane => normal
        (γ (z.1+z.2/2) - γ (z.1-z.2/2) + (d * δ z.2) • ν (z.1-z.2/2)))
        (-1/2) (1/2) := by
  let F : ℝ × Plane → E3 := fun z => γ z.2.2 - γ z.2.1 +
    radius δ d z.1 (z.2.2-z.2.1) • ν z.2.1
  let n := normal ∘ F
  have hF : ContDiff ℝ 2 F := by unfold F radius; fun_prop
  have hne (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (z : Plane) : F (a,z) ≠ 0 :=
    radius_ne hd hδ' hpδ h₀ hi h ha _ _
  have hc (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (z : Plane) :
      ContDiffAt ℝ 2 n (a,z) :=
    ((smooth_normal (hne a ha z)).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp _ hF.contDiffAt
  have hu (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (z : Plane) : ‖n (a,z)‖ = 1 :=
    normal_unit (hne a ha z)
  have h₁ (a : ℝ) : Function.Periodic (fun z => n (a,z)) (1,0) := by
    intro z
    simp [n,F,radius,hpγ z.1,hpν z.1,show z.2-(z.1+1) = z.2-z.1-1 by ring,
      hpδ.sub_eq]
  have h₂ (a : ℝ) : Function.Periodic (fun z => n (a,z)) (0,1) := by
    intro z
    simp [n,F,radius,hpγ z.2,show z.2+1-z.1 = z.2-z.1+1 by ring,hpδ (z.2-z.1)]
  have hstart : (fun z : Plane => normal (γ z.2 - (γ z.1 - d • ν z.1))) =
      fun z => n (0,z) := by
    funext z
    simp [n,F,radius]
    congr 1
    abel
  have hfinish :
      (fun z : Plane => n (1,(z.1-z.2/2,z.1+z.2/2))) =
      (fun z : Plane => normal
        (γ (z.1+z.2/2) - γ (z.1-z.2/2) + (d * δ z.2) • ν (z.1-z.2/2))) := by
    funext z
    simp [n,F,radius,show z.1+z.2/2-(z.1-z.2/2) = z.2 by ring]
  have h₃ : ContDiff ℝ 1 (fun z => n (1,z)) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      ((hc _ (right_mem_Icc.mpr zero_le_one) z).of_le (by simp : (1:ℕ∞ω) ≤ 2)).comp z
        (f := fun y : Plane => ((1:ℝ),y)) (by fun_prop)
  rw [Link,hstart,torus_homotopy_segment hc hu (fun a _ => h₁ a) (fun a _ => h₂ a),
    symmetric_swept h₃ (h₁ _) (h₂ _),hfinish]

end StationaryEnds.RiemannianAppendix.Cut.Spin
