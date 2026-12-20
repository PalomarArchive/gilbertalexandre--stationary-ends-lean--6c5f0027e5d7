module

public import StationaryEnds.RiemannianAppendix.IndexForm

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped RealInnerProductSpace
namespace JacobiPair

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

def pair (x y : ℝ) := x • e 0 + y • e 1

@[simp] theorem pair₀ (x y : ℝ) : pair x y 0 = x := by
  simp [pair,e]

@[simp] theorem pair₁ (x y : ℝ) : pair x y 1 = y := by
  simp [pair,e]

@[simp] theorem pair_eq_zero {x y : ℝ} : pair x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨by rw [← pair₀ x y,h]; rfl, by rw [← pair₁ x y,h]; rfl⟩
  · rintro ⟨rfl,rfl⟩
    simp [pair]

theorem deriv_pair {a b : ℝ → ℝ} {t u v : ℝ} (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun s => pair (a s) (b s)) (pair u v) t :=
  (ha.smul_const _).add (hb.smul_const _)

def proj (i j : Fin 2) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj i).smulRight (e j)

variable {T : ℝ} (P : JacobiPair T)

def curvature (t : ℝ) : Plane →L[ℝ] Plane :=
  P.k t • proj 0 0 + P.m t • (proj 0 1 + proj 1 0) + P.n t • proj 1 1

theorem curvature_apply (t : ℝ) (v : Plane) : P.curvature t v =
    pair (P.k t * v 0 + P.m t * v 1) (P.m t * v 0 + P.n t * v 1) := by
  have h (i : Fin 2) : EuclideanSpace.proj i v = v i := rfl
  simp only [curvature,proj,pair,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,h]
  module

theorem curvature_symm (t : ℝ) (v w : Plane) :
    ⟪P.curvature t v,w⟫ = ⟪P.curvature t w,v⟫ := by
  simp only [curvature_apply,PiLp.inner_apply,Fin.sum_univ_two,pair₀,pair₁,Real.inner_apply]
  ring

def position (x y s : ℝ) := pair (P.a s*x + P.b s*y) (P.c s*x + P.d s*y)

def velocity (x y s : ℝ) := pair (P.u s*x + P.v s*y) (P.w s*x + P.z s*y)

theorem position_deriv (x y : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivAt (P.position x y) (P.velocity x y t) t := by
  obtain ⟨ha,hb,hc,hd,_⟩ := P.equations t ht
  exact deriv_pair ((ha.mul_const x).add (hb.mul_const y))
    ((hc.mul_const x).add (hd.mul_const y))

theorem velocity_deriv (x y : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivAt (P.velocity x y) (-(P.curvature t (P.position x y t))) t := by
  obtain ⟨_,_,_,_,hu,hv,hw,hz⟩ := P.equations t ht
  refine (deriv_pair ((hu.mul_const x).add (hv.mul_const y))
    ((hw.mul_const x).add (hz.mul_const y))).congr_deriv ?_
  rw [P.curvature_apply]
  simp only [position,pair₀,pair₁]
  unfold pair
  module

theorem det_ne (hsmooth : ContinuousOn P.curvature (Ico 0 T))
    (h : IndexForm.Stable P.curvature T) {s : ℝ} (hs : s ∈ Ioo 0 T) : P.det s ≠ 0 := by
  have h' (x y : ℝ) (h₁ : P.a s*x+P.b s*y = 0) (h₂ : P.c s*x+P.d s*y = 0) :
      x = 0 ∧ y = 0 := by
    have ht : Icc 0 s ⊆ Ico 0 T := fun _ ht => ⟨ht.1,ht.2.trans_lt hs.2⟩
    have he := h.initial_zero hs (hsmooth.mono ht) (fun t _ => P.curvature_symm t)
      (fun _ hu => P.position_deriv x y (ht hu)) (fun _ hu => P.velocity_deriv x y (ht hu))
      (by obtain ⟨ha,hb,hc,hd⟩ := P.base; simp [position,ha,hb,hc,hd])
      (pair_eq_zero.mpr ⟨h₁,h₂⟩)
    obtain ⟨hu,hv,hw,hz⟩ := P.initial
    simpa [velocity,hu,hv,hw,hz] using he
  intro hz
  unfold det at hz
  obtain ⟨hb,ha⟩ := h' (P.b s) (-P.a s) (by ring) (by linarith)
  obtain ⟨hd,hc⟩ := h' (P.d s) (-P.c s) (by linarith) (by ring)
  have he := h' 1 0 (by linarith) (by linarith)
  exact one_ne_zero he.1

end JacobiPair
end StationaryEnds.RiemannianAppendix
