module

public import StationaryEnds.RiemannianAppendix.MetricConnection

/-!
# Second variation of a three-dimensional determinant

The only contact with the prescribed volume law can be from the
negative time side. Derivatives through order two at the initial
time are nevertheless fixed by that law.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology

/-- Values and the first two derivatives of a function at zero. -/
def TwoDerivatives (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  f 0 = a ∧ ∃ d : ℝ → ℝ, (∀ t, HasDerivAt f (d t) t) ∧ d 0 = b ∧ HasDerivAt d c 0

namespace TwoDerivatives

variable {f g : ℝ → ℝ} {a b c d e k : ℝ}

theorem add (hf : TwoDerivatives f a b c) (hg : TwoDerivatives g d e k) :
    TwoDerivatives (fun t => f t + g t) (a+d) (b+e) (c+k) := by
  obtain ⟨rfl,p,hp,rfl,hp'⟩ := hf
  obtain ⟨rfl,q,hq,rfl,hq'⟩ := hg
  exact ⟨rfl,fun t => p t + q t,fun t => (hp t).fun_add (hq t),rfl,hp'.fun_add hq'⟩

theorem sub (hf : TwoDerivatives f a b c) (hg : TwoDerivatives g d e k) :
    TwoDerivatives (fun t => f t - g t) (a-d) (b-e) (c-k) := by
  obtain ⟨rfl,p,hp,rfl,hp'⟩ := hf
  obtain ⟨rfl,q,hq,rfl,hq'⟩ := hg
  exact ⟨rfl,fun t => p t - q t,fun t => (hp t).fun_sub (hq t),rfl,hp'.fun_sub hq'⟩

theorem mul (hf : TwoDerivatives f a b c) (hg : TwoDerivatives g d e k) :
    TwoDerivatives (fun t => f t * g t) (a*d) (b*d+a*e) (c*d+2*b*e+a*k) := by
  obtain ⟨rfl,p,hp,rfl,hp'⟩ := hf
  obtain ⟨rfl,q,hq,rfl,hq'⟩ := hg
  refine ⟨rfl,fun t => p t * g t + f t * q t,fun t => (hp t).fun_mul (hq t),rfl,?_⟩
  exact ((hp'.fun_mul (hq 0)).fun_add ((hp 0).fun_mul hq')).congr_deriv (by ring)

theorem same_left (hf : TwoDerivatives f a b c) (hg : TwoDerivatives g a e k)
    (he : f =ᶠ[𝓝[<] (0:ℝ)] g) : b = e ∧ c = k := by
  obtain ⟨hf₀,p,hp,rfl,hp'⟩ := hf
  obtain ⟨hg₀,q,hq,rfl,hq'⟩ := hg
  have hδ := uniqueDiffWithinAt_Iio (0:ℝ)
  have h₁ : p 0 = q 0 := by
    have hh := (hq 0).hasDerivWithinAt.congr_of_eventuallyEq he (hf₀.trans hg₀.symm)
    exact ((hp 0).hasDerivWithinAt.derivWithin hδ).symm.trans (hh.derivWithin hδ)
  have h₂ : p =ᶠ[𝓝[<] (0:ℝ)] q := by
    have hu := (eventually_nhdsWithin_iff.mp he).eventually_nhds
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    have heq : f =ᶠ[𝓝 t] g := by
      filter_upwards [ht,isOpen_Iio.mem_nhds ht'] with s hs hs' using hs hs'
    exact (hp t).unique ((hq t).congr_of_eventuallyEq heq)
  exact ⟨h₁,(hp'.hasDerivWithinAt.derivWithin hδ).symm.trans
    ((hq'.hasDerivWithinAt.congr_of_eventuallyEq h₂ h₁).derivWithin hδ)⟩

theorem sixth : TwoDerivatives (fun t => (1+t)^6) 1 6 30 := by
  refine ⟨by norm_num,fun t => 6*(1+t)^5,fun t => ?_,by norm_num,?_⟩
  · simpa using! (((hasDerivAt_id' t).const_add 1).pow 6)
  · have h := ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 5).const_mul 6)
    norm_num at h
    exact h

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

set_option maxHeartbeats 1500000 in
theorem det {M : ℝ → Mat} {H D : Mat}
    (h : ∀ i j, TwoDerivatives (fun t => M t i j) ((1:Mat) i j) (H i j) (D i j)) :
    TwoDerivatives (fun t => (M t).det) 1 H.trace
      (D.trace + H.trace^2 - (H * H).trace) := by
  have p (i j k : Fin 3) := ((h 0 i).mul (h 1 j)).mul (h 2 k)
  have he := (((((p 0 1 2).sub (p 0 2 1)).sub (p 1 0 2)).add (p 1 2 0)).add
    (p 2 0 1)).sub (p 2 1 0)
  simp only [Matrix.det_fin_three]
  convert he using 1 <;>
    norm_num [Matrix.one_apply,Matrix.trace,Fin.sum_univ_three,Matrix.mul_apply]
  ring

end TwoDerivatives
end StationaryEnds.RiemannianAppendix.MetricConnection
