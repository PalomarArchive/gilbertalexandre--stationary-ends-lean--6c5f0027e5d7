module

public import StationaryEnds.RiemannianAppendix.RibbonGluing

/-!
# Parallel transport and a closing chord

Work with exponential variations on the oriented double followed by
its nonexpanding fold. The speed inequality on each subinterval and
the Jacobi equation give variation bounds in the piece. Iterate the
parallel ribbon, then append the straight chord in one tangent space.
Both are evaluated by the same folded exponential.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real Matrix


namespace Cut

variable {P : Type*} [MetricSpace P]

/-- The Jacobi field in a parallel frame along each geodesic of a
variation. The speed inequality uses the lifted speed before folding.
Values at exceptional base parameters may be extended by the zero
solution of the linear equation. -/
structure JacobiRibbon (A : Plane → P) (K U V : ℝ) where
  continuous : ContinuousOn A square
  J : ℝ → ℝ → E3
  B : ℝ → ℝ → E3
  R : ℝ → ℝ → E3 →L[ℝ] E3
  first : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (J s) (B s t) t
  second : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (B s) (-(R s t (J s t))) t
  curvature : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖R s t‖ ≤ K
  initial : ∀ s ∈ Icc (0:ℝ) 1, ‖J s 0‖ ≤ U
  derivative : ∀ s ∈ Icc (0:ℝ) 1, ‖B s 0‖ ≤ V
  top : IntervalIntegrable (fun s => ‖J s 1‖) volume 0 1
  base : IntervalIntegrable (fun s => ‖J s 0‖) volume 0 1
  vertical : IntervalIntegrable (fun s => ‖B s 0‖) volume 0 1
  speed : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b →
    dist (A (1,b)) (A (1,a)) ≤ ∫ s in a..b, ‖J s 1‖

theorem JacobiRibbon.variation {A : Plane → P} {K U V : ℝ} (J : JacobiRibbon A K U V)
    (hK : 0 ≤ K) :
    eVariationOn (fun s => A (1,s)) (Icc 0 1) ≤ ENNReal.ofReal (exp ((1+K)/2) * (U+V)) := by
  let g := fun s => ‖J.J s 1‖
  let u := fun t => ∫ s in (0:ℝ)..t, g s
  have h₁ : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b →
      dist (A (1,b)) (A (1,a)) ≤ u b - u a := by
    intro a ha b hb hab
    have hi : IntervalIntegrable g volume 0 a := J.top.mono_set (by
      rw [uIcc_of_le zero_le_one,uIcc_of_le ha.1]
      exact Icc_subset_Icc le_rfl ha.2)
    have hi' : IntervalIntegrable g volume a b := J.top.mono_set (by
      rw [uIcc_of_le zero_le_one,uIcc_of_le hab]
      exact Icc_subset_Icc ha.1 hb.2)
    unfold u
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hi',add_sub_cancel_left]
    exact J.speed _ ha _ hb hab
  have h₂ := rejoined_loop_length_le hK J.first J.second J.curvature J.top J.base J.vertical
  have h₃ := intervalIntegral.integral_mono_on zero_le_one J.base
    (intervalIntegrable_const (c := U)) J.initial
  have h₄ := intervalIntegral.integral_mono_on zero_le_one J.vertical
    (intervalIntegrable_const (c := V)) J.derivative
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at h₃ h₄
  refine (variation_bound (p := fun t => A (1,t)) h₁).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold u
  rw [intervalIntegral.integral_same,sub_zero]
  exact h₂.trans (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (exp_pos _).le)

abbrev Vector := Fin 3 → ℝ
abbrev Frame := Matrix (Fin 3) (Fin 3) ℝ

def parallelFan (e : P → Vector → P) (γ : RectLoop P) (R : ℝ → Frame) (v : Vector)
    (z : Plane) := e (γ.path z.2) (z.1 • (R z.2 *ᵥ v))

def chordFan (e : P → Vector → P) (p : P) (v w : Vector) (z : Plane) :=
  e p (z.1 • ((1-z.2) • v + z.2 • w))

/-- Parallel frames along the base loop. The initial vertical
derivative is zero for each parallel ribbon. -/
structure Parallel (e : P → Vector → P) (γ : RectLoop P) (ℓ D K : ℝ) where
  R : ℝ → Frame
  initial : R 0 = 1
  orthogonal : ∀ t ∈ Icc (0:ℝ) 1, (R t)ᵀ * R t = 1
  basis : Frame
  ortho : basisᵀ * basis = 1
  angle : ℝ
  terminal : R 1 = basis * rotZ angle * basisᵀ
  variation : ∀ v, sqNorm3 v ≤ D^2 → JacobiRibbon (parallelFan e γ R v) K ℓ 0

/-- Geometric primitives for the oriented double. The map `e` is the
exponential followed by the fold. Only initial vectors of length at
most the diameter `D` occur. `K` bounds the tidal operator along them. -/
structure Transport (P : Type*) [MetricSpace P] (D K : ℝ) where
  e : P → Vector → P
  origin : ∀ p, e p 0 = p
  reach : ∀ p q, ∃ v, sqNorm3 v ≤ D^2 ∧ e p v = q
  chord : ∀ p v w, sqNorm3 v ≤ D^2 → sqNorm3 w ≤ D^2 →
    JacobiRibbon (chordFan e p v w) K 0 (√(sqNorm3 (v-w)))
  lift : ∀ (γ : RectLoop P) (ℓ : ℝ), 0 < ℓ →
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (γ.path s) (γ.path t) ≤ ℓ * dist s t) →
    Parallel e γ ℓ D K

namespace Parallel

variable {e : P → Vector → P} {γ : RectLoop P} {ℓ D K : ℝ} (A : Parallel e γ ℓ D K)

def moved (j : ℕ) (v : Vector) := (A.R 1)^j *ᵥ v

theorem moved_zero (v : Vector) : A.moved 0 v = v := by simp [moved]

theorem moved_succ (j : ℕ) (v : Vector) : A.moved (j+1) v = A.R 1 *ᵥ A.moved j v := by
  rw [moved,moved,pow_succ',mulVec_mulVec]

theorem moved_norm (j : ℕ) (v : Vector) : sqNorm3 (A.moved j v) = sqNorm3 v := by
  induction j with
  | zero => rw [A.moved_zero]
  | succ j ih =>
    rw [A.moved_succ,sqNorm3_mulVec_of_orthogonal (A.orthogonal 1 (right_mem_Icc.mpr zero_le_one)),ih]

theorem iterate (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) (hD : 0 ≤ D) :
    ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ)*ℓ ≤ 2*√ℓ ∧
      ∀ v, sqNorm3 v ≤ D^2 → √(sqNorm3 (A.moved k v - v)) ≤ 2*π*√ℓ*D := by
  obtain ⟨k,hk,-,hl,hv⟩ := holonomy_pigeonhole A.ortho A.angle hℓ hℓ'
  refine ⟨k,hk,hl,fun v he => Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  have hh := hv v
  rw [← A.terminal,sub_mulVec,one_mulVec] at hh
  rw [mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

end Parallel

namespace Transport

variable {γ : RectLoop P} {ℓ D K : ℝ} (T : Transport P D K)

theorem assembled (A : Parallel T.e γ ℓ D K) (hK : 0 ≤ K) (hℓ : 0 ≤ ℓ)
    {k : ℕ} (hk : 1 ≤ k) {v : Vector} (hv : sqNorm3 v ≤ D^2) :
    ∃ C : Cylinder P, C.Iterates γ k ∧ C.top 0 = T.e (γ.path 0) v ∧
      eVariationOn C.top (Icc 0 1) ≤ ENNReal.ofReal
        (exp ((1+K)/2) * ((k:ℝ)*ℓ + √(sqNorm3 (A.moved k v - v)))) := by
  let S := fun j => parallelFan T.e γ A.R (A.moved j v)
  let W := chordFan T.e (γ.path 0) (A.moved k v) v
  have hN (j : ℕ) : sqNorm3 (A.moved j v) ≤ D^2 := by rw [A.moved_norm]; exact hv
  let J := fun j => A.variation _ (hN j)
  let B := T.chord (γ.path 0) (A.moved k v) v (hN k) hv
  let F := fun j => if j < k then S j else W
  have hS (j : ℕ) (t : ℝ) : S j (t,0) = T.e (γ.path 0) (t • A.moved j v) := by
    simp [S,parallelFan,A.initial]
  have hE (j : ℕ) (t : ℝ) : S j (t,1) = T.e (γ.path 0) (t • A.moved (j+1) v) := by
    simp [S,parallelFan,γ.closed,A.moved_succ]
  have hW (t : ℝ) : W (t,0) = T.e (γ.path 0) (t • A.moved k v) := by
    simp [W,chordFan]
  have hV (t : ℝ) : W (t,1) = T.e (γ.path 0) (t • v) := by simp [W,chordFan]
  have hc : ∀ j ≤ k, ContinuousOn (F j) square := by
    intro j _
    unfold F
    split_ifs
    · exact (J j).continuous
    · exact B.continuous
  have seam : ∀ j < k, ∀ t ∈ Icc (0:ℝ) 1, F j (t,1) = F (j+1) (t,0) := by
    intro j hj t _
    simp only [F,ite_eq_left hj,hE]
    split_ifs with h
    · rw [hS]
    · rw [hW,show j+1 = k by omega]
  have last : ∀ t ∈ Icc (0:ℝ) 1, F 0 (t,0) = F k (t,1) := by
    intro t _
    rw [show F 0 = S 0 from ite_eq_left hk,show F k = W from ite_eq_right (lt_irrefl _),
      hS,hV,A.moved_zero]
  let R : Cylinder.Ribbons P k := ⟨F,hc,seam,last⟩
  obtain ⟨C,hC⟩ := R.glue
  have fit : ∀ j ≤ k, ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
      C.H (t,Cylinder.slot k j a) = F j (t,a) := hC
  refine ⟨C,⟨?_,?_⟩,?_,?_⟩
  · intro j hj t ht
    rw [Cylinder.bottom,fit j hj.le _ (left_mem_Icc.mpr zero_le_one) _ ht,
      show F j = S j from ite_eq_left hj]
    simp [S,parallelFan,T.origin]
  · intro t ht
    rw [Cylinder.bottom,fit k le_rfl _ (left_mem_Icc.mpr zero_le_one) _ ht,
      show F k = W from ite_eq_right (lt_irrefl _)]
    simp [W,chordFan,T.origin]
  · have he := fit 0 (Nat.zero_le k) 1 (right_mem_Icc.mpr zero_le_one) 0
      (left_mem_Icc.mpr zero_le_one)
    rw [Cylinder.slot_zero,Cylinder.time_zero,show F 0 = S 0 from ite_eq_left hk,
      hS,A.moved_zero,one_smul] at he
    exact he
  let L := fun j => exp ((1+K)/2) * (if j < k then ℓ else √(sqNorm3 (A.moved k v - v)))
  have hL : ∀ j ≤ k, 0 ≤ L j := by intros; unfold L; split_ifs <;> positivity
  have hbound : ∀ j ≤ k, eVariationOn (fun s => F j (1,s)) (Icc 0 1) ≤ ENNReal.ofReal (L j) := by
    intro j _
    unfold L F
    split_ifs
    · simpa only [add_zero] using (J j).variation hK
    · simpa only [zero_add] using B.variation hK
  have hsum : ∑ j ∈ Finset.range (k+1), L j =
      exp ((1+K)/2) * ((k:ℝ)*ℓ + √(sqNorm3 (A.moved k v - v))) := by
    rw [Finset.sum_range_succ]
    have he : ∑ j ∈ Finset.range k, L j = ∑ _j ∈ Finset.range k, exp ((1+K)/2) * ℓ :=
      Finset.sum_congr rfl (fun j hj => by unfold L; rw [ite_eq_left (Finset.mem_range.mp hj)])
    rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    unfold L
    rw [ite_eq_right (lt_irrefl _)]
    ring
  rw [← hsum]
  exact R.variation hC hL hbound

include T in
/-- The iteration is chosen once at the basepoint and serves every
target point in the piece. -/
theorem rejoin (γ : RectLoop P) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hℓ : 0 < γ.length) (hℓ' : γ.length ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ p : P, ∃ β : RectLoop P, β.path 0 = p ∧
      β.length ≤ exp ((1+K)/2) * (2+2*π*D) * √γ.length ∧
      ∀ f : C(P,Circle), winding f β = (k:ℤ) * winding f γ := by
  obtain ⟨α,hα,hperiod⟩ := γ.arclength hℓ
  let A := T.lift α γ.length hℓ hα
  obtain ⟨k,hk,hk',hangle⟩ := A.iterate hℓ hℓ' hD
  refine ⟨k,hk,fun p => ?_⟩
  obtain ⟨v,hv,hp⟩ := T.reach (α.path 0) p
  obtain ⟨C,hbase,htop,hlen⟩ := T.assembled A hK hℓ.le hk hv
  have hin : BoundedVariationOn C.top (Icc 0 1) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen
  let β : RectLoop P := ⟨C.top,C.top_cont,C.closed _ (right_mem_Icc.mpr zero_le_one),hin⟩
  refine ⟨β,htop.trans hp,?_,fun f => by rw [hbase.top_winding (β := β) rfl f,hperiod]⟩
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  refine he.trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add hk' (hangle v hv)) (exp_pos ((1+K)/2)).le
  linarith


end Transport


end Cut

end StationaryEnds.RiemannianAppendix
