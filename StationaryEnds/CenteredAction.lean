module

public import StationaryEnds.CompactRotation
public import StationaryEnds.MomentCovariance
public import StationaryEnds.CompactClassification

/-!
# Centered moments under orthogonal frame changes

This is the action on the moments of a rotated representative itself.
Time reversal and the determinant of the frame transformation each
change the sign of the current potential.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

open CoordinateHansen Full4D XSpace Hansen

abbrev ListPair := Moments × Moments

def First (m : ListPair) (n : ℕ) : Prop :=
  (m.1 n ≠ 0 ∨ m.2 n ≠ 0) ∧ ∀ k < n, m.1 k = 0 ∧ m.2 k = 0

def Centered (m : ListPair) : Prop :=
  ∀ n, First m n → IsCentered m.1 m.2 n 0

def action (O : Eikonal.Mat) (ε : ℝ) (m : ListPair) : ListPair :=
  (actM O m.1, actJ O ε m.2)

variable {O : Eikonal.Mat} {ε : ℝ} {m : ListPair} {k n : ℕ}

theorem first_unique (h : First m n) (h' : First m k) : n = k := by
  rcases lt_trichotomy n k with he | he | he
  · obtain ⟨hs, ht⟩ := h'.2 n he
    exact (h.1.elim (fun f => (f hs).elim) (fun f => (f ht).elim))
  · exact he
  · obtain ⟨hs, ht⟩ := h.2 k he
    exact (h'.1.elim (fun f => (f hs).elim) (fun f => (f ht).elim))

theorem center_unique (ha : Admissible m) (hf : First m n) :
    ∃! v : E3, IsCentered m.1 m.2 n v := by
  obtain ⟨k, hk, h₀, _, he⟩ := theorem1_origin_centering ha.1 ha.2.1 ⟨n, hf.1⟩
  rwa [first_unique hf ⟨hk, h₀⟩]

theorem first_exists (h : m ≠ 0) (ha : Admissible m) : ∃ n, First m n := by
  have he : ∃ n, m.1 n ≠ 0 ∨ m.2 n ≠ 0 := by
    by_contra! hh
    exact h (Prod.ext (funext fun n => (hh n).1) (funext fun n => (hh n).2))
  obtain ⟨n, hn, h₀, _⟩ := theorem1_origin_centering ha.1 ha.2.1 he
  exact ⟨n, hn, h₀⟩

theorem centered_zero : Centered 0 := by
  intro n h
  exact h.1.elim (fun f => (f rfl).elim) (fun f => (f rfl).elim)

theorem action_first (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    First (action O ε m) n ↔ First m n := by
  have h₁ (k : ℕ) : actM O m.1 k = 0 ↔ m.1 k = 0 := by
    rw [← norm_eq_zero, norm_actM hO, norm_eq_zero]
  have h₂ (k : ℕ) : actJ O ε m.2 k = 0 ↔ m.2 k = 0 := by
    rw [← norm_eq_zero, norm_actJ hO hε, norm_eq_zero]
  simp only [First, action, ne_eq, h₁, h₂]

theorem action_centered (ha : Admissible m) (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    Centered (action O ε m) ↔ Centered m := by
  have he : rotE O 0 = 0 := by simp [rotE]; exact Matrix.mulVec_zero O
  simp only [Centered, action_first hO hε]
  exact forall_congr' fun n => imp_congr_right fun _ => by
    unfold action
    rw [isCentered_act hO hε ha.1 ha.2.1, he]

theorem action_identity (m : ListPair) : action 1 1 m = m := by
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;>
    simp [action, actM, actJ, rot_one]

theorem action_zero (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) : action O ε 0 = 0 := by
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · exact norm_eq_zero.mp ((norm_actM hO 0 n).trans norm_zero)
  · exact norm_eq_zero.mp ((norm_actJ hO hε 0 n).trans norm_zero)

theorem action_zero_iff (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    action O ε m = 0 ↔ m = 0 := by
  constructor
  · intro he
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
    · have h : actM O m.1 n = 0 := congrFun (congrArg Prod.fst he) n
      exact norm_eq_zero.mp ((norm_actM hO m.1 n).symm.trans (norm_eq_zero.mpr h))
    · have h : actJ O ε m.2 n = 0 := congrFun (congrArg Prod.snd he) n
      exact norm_eq_zero.mp ((norm_actJ hO hε m.2 n).symm.trans (norm_eq_zero.mpr h))
  · rintro rfl
    exact action_zero hO hε

theorem Compact.pullback (A : Compact) (hO : Oᵀ * O = 1)
    {φ : Point → ℝ} (hp : AnalyticAt ℝ φ 0) :
    Pullback (pullMetric (orientSpace O) A.g) (inverse (pullMetric (orientSpace O) A.g))
      A.g (inverse A.g) (φ ∘ orientSpace O) φ (orientSpace O) 0 := by
  have ho := orient_chart A.chart hO
  have ht : AnalyticAt ℝ φ (orientSpace O 0) := by rwa [orient_zero]
  refine ⟨⟨ho.c3, ho.metric, ho.inv_an, ht.comp (orient_smooth O 0)⟩,
    ?_, orient_smooth _ _, EventuallyEq.refl _ _, EventuallyEq.refl _ _⟩
  rw [orient_zero]
  exact ⟨A.chart.c3, A.chart.metric, A.chart.inv_an, hp⟩

theorem Compact.rotate_moments (A : Compact) (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    (A.rotate hO hε).moments = action O ε A.moments := by
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · exact (A.pullback hO A.mass).rotated (orient_zero O) (orient_jac O 0) hO n
  · have H := A.pullback hO A.current
    exact (H.src.moments_scale (ε * O.det) n).trans
      (congrArg ((ε * O.det) • ·) (H.rotated (orient_zero O) (orient_jac O 0) hO n))

theorem Compact.rotate_centered (A : Compact) (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    Centered (A.rotate hO hε).moments ↔ Centered A.moments := by
  rw [A.rotate_moments hO hε, action_centered A.admissible hO hε]

theorem orient_det (O : Eikonal.Mat) (ε : ℝ) (p : Event) :
    (jacMat (orientProduct O ε) p).det = ε * O.det := by
  rw [orientProduct_jac]
  exact det_affA ε 0 O

theorem orient_positive (hO : O.det = 1) : Oriented innerEnd (orientProduct O 1) := by
  exact Eventually.of_forall fun x => by rw [orient_det, hO]; norm_num

end

end StationaryEnds.Punctured
