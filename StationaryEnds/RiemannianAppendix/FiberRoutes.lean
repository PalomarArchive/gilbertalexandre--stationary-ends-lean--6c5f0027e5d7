module

public import StationaryEnds.RiemannianAppendix.FiberPath

/-!
# Bounds along lifted face routes

Use deck translations to start each arc at the previous endpoint.
The bound on the first coordinate and on the calibrating primitive
holds simultaneously for the resulting endpoint.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Fiber

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable {A : Angles Φ P} (B : MetricFace C Φ μ P)
variable {K N : ℝ} {U : Plane → ℝ}
variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

structure Control (A : Angles Φ P) (g : E3 → Bil3) (U : Plane → ℝ) (K N : ℝ) : Prop where
  base : Differential (g := g) A Prod.fst K
  primitive : Differential (g := g) A U N

def Walk (A : Angles Φ P) (U : Plane → ℝ) (K N : ℝ) (x y : X) (l : ℝ) : Prop :=
  ∀ z, Φ (A.u z) = x → ∃ v, Φ (A.u v) = y ∧
    |v.1 - z.1| ≤ K * l ∧ |U v - U z| ≤ N * l

variable {x y b : X} {l m : ℝ}

omit [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem Walk.join (hp : Walk A U K N x y l) (hq : Walk A U K N y b m) :
    Walk A U K N x b (l+m) := by
  intro z hz
  obtain ⟨u,hu,hu',hu''⟩ := hp z hz
  obtain ⟨v,hv,hv',hv''⟩ := hq u hu
  exact ⟨v,hv,(abs_sub_le _ u.1 _).trans (by linarith),
    (abs_sub_le _ (U u) _).trans (by linarith)⟩

variable (h : Control A g U K N)

set_option maxHeartbeats 600000 in
include h B in
theorem Control.path {γ : ℝ → E3} (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Φ (γ t) ∈ frontier P.U) :
    Walk A U K N (Φ (γ 0)) (Φ (γ 1)) (arcLength g γ) ∧
      Walk A U K N (Φ (γ 1)) (Φ (γ 0)) (arcLength g γ) := by
  obtain ⟨p,hp,he⟩ := lift_arc A B γ hc hs
  let q := fun i j : ℤ => fun t => p t + ((i:ℝ),(j:ℝ))
  have hq (i j : ℤ) : ContinuousOn (q i j) (Icc 0 1) := hp.add continuousOn_const
  have he' (i j : ℤ) (t : ℝ) (ht : t ∈ Icc 0 1) : A.u (q i j t) = γ t := by
    rw [← he t ht]
    exact (A.fibers _ _).mpr (flatTorus.integer_shift _ _ _)
  have hp₀ := he 0 (left_mem_Icc.mpr zero_le_one)
  have hp₁ := he 1 (right_mem_Icc.mpr zero_le_one)
  constructor
  · intro z hz
    obtain ⟨i,j,rfl⟩ := flatTorus.fibers (p 0) z ((A.fibers _ _).mp
      (hp₀.trans (Φ.injective hz.symm)))
    exact ⟨q i j 1,congrArg Φ (he' i j 1 (right_mem_Icc.mpr zero_le_one)),
      h.base.increment A hc (hq i j) (he' i j) C,
      h.primitive.increment A hc (hq i j) (he' i j) C⟩
  intro z hz
  obtain ⟨i,j,rfl⟩ := flatTorus.fibers (p 1) z ((A.fibers _ _).mp
    (hp₁.trans (Φ.injective hz.symm)))
  refine ⟨q i j 0,congrArg Φ (he' i j 0 (left_mem_Icc.mpr zero_le_one)),?_,?_⟩
  · rw [abs_sub_comm]
    exact h.base.increment A hc (hq i j) (he' i j) C
  rw [abs_sub_comm]
  exact h.primitive.increment A hc (hq i j) (he' i j) C

include h B in
theorem Control.route (hr : FaceRoute g Φ (frontier P.U) x y l) :
    Walk A U K N x y l ∧ Walk A U K N y x l := by
  induction hr with
  | point => exact ⟨fun z hz => ⟨z,hz,by simp,by simp⟩,fun z hz => ⟨z,hz,by simp,by simp⟩⟩
  | arc γ hc hs => exact h.path B hc hs
  | rev _ ih => exact ih.symm
  | add _ _ ih ik => exact ⟨ih.1.join ik.1,by rw [add_comm]; exact ik.2.join ih.2⟩

include h in
theorem Control.near (z w : Plane) {b : ℝ} (hb : R * dist (A.point B z) (A.point B w) < b) :
    ∃ v, A.u w = A.u v ∧ ∃ l < b,
      |v.1-z.1| ≤ K*l ∧ |U v - U z| ≤ N*l := by
  have hh : sInf {l | FaceRoute g Φ (frontier P.U) (Φ (A.u z)) (Φ (A.u w)) l} < b := by
    change R * T.distance g Φ (Φ (A.u z)) (Φ (A.u w)) < b at hb
    rwa [B.F.distance_eq B.scale B.regular (A.mem z) (A.mem w),mul_div_cancel₀ _ B.scale.ne'] at hb
  have hn : {l | FaceRoute g Φ (frontier P.U) (Φ (A.u z)) (Φ (A.u w)) l}.Nonempty :=
    B.F.route B.scale B.regular (A.mem z) (A.mem w)
  obtain ⟨l,hl,hl'⟩ := exists_lt_of_csInf_lt hn hh
  obtain ⟨v,hv,hv',hv''⟩ := (h.route B hl).1 z rfl
  exact ⟨v,Φ.injective hv.symm,l,hl',hv',hv''⟩

theorem integral_turn {x y : ℝ} {i : ℤ} (hx : |x| ≤ 1/2) (he : y = x + i)
    (hy : |y| < 1/2) : i = 0 := by
  have hi : |(i:ℝ)| < 1 := by
    rw [abs_le] at hx
    rw [abs_lt] at hy ⊢
    constructor <;> linarith
  have hi' : |i| < 1 := by exact_mod_cast hi
  rw [abs_lt] at hi'
  omega

theorem diameter (hs : Differential (g := g) A Prod.fst K) (hK : 0 < K) :
    1/2 ≤ K * (R * diam (univ : Set B.Point)) := by
  have hh : Control A g Prod.fst K K := ⟨hs,hs⟩
  let : CompactSpace B.Point := (A.chart B).compactSpace
  let z : Plane := (0,0)
  let t : Plane := (1/2,0)
  by_contra! hlt
  have hd := dist_le_diam_of_mem isCompact_univ.isBounded
    (mem_univ (A.point B z)) (mem_univ (A.point B t))
  have he := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd B.scale.le) hK.le).trans_lt hlt
  obtain ⟨v,hv,l,hl,h₁,_⟩ := hh.near B z t ((lt_div_iff₀' hK).mpr he)
  obtain ⟨i,j,rfl⟩ := flatTorus.fibers t v ((A.fibers _ _).mp hv)
  have h₂ := h₁.trans_lt ((lt_div_iff₀' hK).mp hl)
  have hi : i = 0 := integral_turn (x := (1:ℝ)/2) (by norm_num) (by simp [t,z]) h₂
  subst i
  norm_num [t,z] at h₂

variable {c : ℝ} {H : Coform c} (hh : Control A g H.potential K N)

include hh in
theorem Control.distance (hK : 0 < K) (hN : 0 < N) (z w : Plane)
    (hf : |w.1 - z.1| ≤ 1/2) (he : |H.potential w - H.potential z| ≤ 1/2)
    (hd : K * (R * dist (A.point B z) (A.point B w)) < 1/2) :
    |H.potential w - H.potential z| ≤ N * (R * dist (A.point B z) (A.point B w)) := by
  by_contra! hlt
  obtain ⟨v,hv,l,hl,hl',hl''⟩ := hh.near B z w
    (lt_min ((lt_div_iff₀' hK).mpr hd) ((lt_div_iff₀' hN).mpr hlt))
  obtain ⟨i,j,rfl⟩ := flatTorus.fibers w v ((A.fibers _ _).mp hv)
  obtain ⟨hlk,hln⟩ := lt_min_iff.mp hl
  have h₁ := hl'.trans_lt ((lt_div_iff₀' hK).mp hlk)
  have h₂ := hl''.trans_lt ((lt_div_iff₀' hN).mp hln)
  have hi : i = 0 := integral_turn hf (by simp; ring) h₁
  subst i
  rw [Int.cast_zero,show w + ((0:ℝ),(j:ℝ)) = (w.1,w.2+j) by ext <;> simp,H.drift] at h₂
  have hj : j = 0 := integral_turn he (by ring) (h₂.trans_le he)
  subst j
  simp at h₂

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
