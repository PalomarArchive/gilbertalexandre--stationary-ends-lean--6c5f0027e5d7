module

public import StationaryEnds.RiemannianAppendix.PrimitiveFrame
public import StationaryEnds.RiemannianAppendix.SmoothFlow

/-!
# A smooth transverse field for a twice differentiable periodic lift

Choose finitely many constant directions with positive differential.
Smooth weights depending on two ordinary cosines localize these
choices and retain both lattice periods.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Cut.Primitive

def gap (t : ℝ) := 1 - Real.cos (t * (2*π))

theorem gap_period (t : ℝ) (k : ℤ) : gap (t+k) = gap t := by
  rw [gap,gap,add_mul,Real.cos_add_int_mul_two_pi]

theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (Real.cos_le_one _)

theorem gap_zero {s t : ℝ} (h : gap (t-s) = 0) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (sub_eq_zero.mp h).symm
  have he := mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) hk
  exact ⟨k,by linarith⟩

def separation (z w : Plane) := gap (w.1-z.1) + gap (w.2-z.2)

theorem separation_smooth (z : Plane) : ContDiff ℝ ∞ (separation z) := by
  unfold separation gap
  fun_prop

theorem separation_invariant (z : Plane) : Invariant (separation z) := by
  intro p q he
  obtain ⟨i,j,rfl⟩ := flatTorus.fibers p q he
  rw [separation,separation,Prod.fst_add,Prod.snd_add,
    add_sub_right_comm,add_sub_right_comm p.2,gap_period,gap_period]


theorem separation_zero {z w : Plane} (h : separation z w = 0) :
    flatTorus.φ z = flatTorus.φ w := by
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (gap_nonneg _) (gap_nonneg _)).mp h
  obtain ⟨i,hi⟩ := gap_zero h₁
  obtain ⟨j,hj⟩ := gap_zero h₂
  have he : w = z + ((i:ℝ),(j:ℝ)) := Prod.ext hi hj
  rw [he,flatTorus.integer_shift]

theorem separating {f : Plane → ℝ} (hf : Continuous f) (hp : Invariant f)
    (z : Plane) (hz : 0 < f z) :
    ∃ r : ℝ, 0 < r ∧ ∀ w, separation z w < r → 0 < f w := by
  let S := square ∩ {w | f w ≤ 0}
  have hs : IsCompact S := (show IsCompact square from isCompact_Icc).inter_right
    (isClosed_le hf continuous_const)
  by_cases hn : S.Nonempty
  · obtain ⟨w,hw,hmin⟩ := hs.exists_isMinOn hn (separation_smooth z).continuous.continuousOn
    have he : 0 < separation z w := by
      refine lt_of_le_of_ne (add_nonneg (gap_nonneg _) (gap_nonneg _)) (fun h => ?_)
      exact hw.2.not_gt (hz.trans_eq (hp _ _ (separation_zero h.symm)))
    refine ⟨_,he,fun x hx => ?_⟩
    obtain ⟨p,hp',he'⟩ := representative x
    rw [separation_invariant z _ _ he'] at hx
    rw [hp _ _ he']
    exact lt_of_not_ge fun hi => hx.not_ge (hmin ⟨hp',hi⟩)
  refine ⟨1,zero_lt_one,fun x _ => ?_⟩
  obtain ⟨p,hp',he'⟩ := representative x
  rw [hp _ _ he']
  exact lt_of_not_ge fun hi => hn ⟨p,hp',hi⟩


variable {F : Plane → ℝ} {a b : ℤ}

theorem positive_direction {l : Plane →L[ℝ] ℝ} (hn : l ≠ 0) : ∃ u, 0 < l u := by
  by_contra! h
  exact hn (by
    apply ContinuousLinearMap.ext
    intro u
    have he := h (-u)
    rw [map_neg] at he
    exact le_antisymm (h u) (neg_nonpos.mp he))

theorem smooth_direction (h : PeriodicLift F a b) (hd : ∀ z, fderiv ℝ F z ≠ 0) :
    ∃ X : Plane → Plane, ContDiff ℝ ∞ X ∧ Invariant X ∧ ∀ z, 0 < fderiv ℝ F z (X z) := by
  classical
  choose V hV using fun z => positive_direction (hd z)
  have hI := slope_invariant h
  choose r hr hg using fun z => separating
    (f := fun w => fderiv ℝ F w (V z))
    ((h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun x y he => DFunLike.congr_fun (hI x y he) _) z (hV z)
  let φ (z w : Plane) := Real.smoothTransition (r z - separation z w)
  have hs (z) : ContDiff ℝ ∞ (φ z) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (separation_smooth z))
  have hp (z) : Invariant (φ z) := by
    intro x y he
    unfold φ
    rw [separation_invariant z x y he]
  have hu (x : Plane) (_ : x ∈ square) : {w | 0 < φ x w} ∈ 𝓝 x := by
    have hx : 0 < φ x x := Real.smoothTransition.pos_of_pos (by simpa [separation,gap] using hr x)
    exact (hs x).continuous.continuousAt (lt_mem_nhds hx)
  obtain ⟨t,_,ht⟩ := (show IsCompact square from isCompact_Icc).elim_nhds_subcover
    (fun z => {w | 0 < φ z w}) hu
  refine ⟨fun x => ∑ z ∈ t, φ z x • V z,?_,?_,?_⟩
  · exact ContDiff.sum fun z _ => (hs z).smul contDiff_const
  · intro x y he
    exact Finset.sum_congr rfl fun z _ => by rw [hp z _ _ he]
  intro x
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  obtain ⟨p,hp',he⟩ := representative x
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (ht hp')
  have ht' (w) (hw : φ w x ≠ 0) : 0 < fderiv ℝ F x (V w) :=
    hg w x (lt_of_not_ge (fun hn => hw (Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr hn))))
  have hv : 0 < φ z x := (hp z _ _ he).symm ▸ hz'
  refine Finset.sum_pos' (fun w _ => ?_) ⟨z,hz,mul_pos hv (ht' z hv.ne')⟩
  by_cases hw : φ w x = 0
  · rw [hw,zero_mul]
  exact mul_nonneg (Real.smoothTransition.nonneg _) (ht' _ hw).le


structure Transverse (F : Plane → ℝ) where
  X : Plane → Plane
  smooth : ContDiff ℝ ∞ X
  periodic : Invariant X
  ε : ℝ
  pos : 0 < ε
  lower : ∀ z, ε ≤ fderiv ℝ F z (X z)
  flow : Evolutions.FullFlow X

theorem transverse (h : PeriodicLift F a b) (hd : ∀ z, fderiv ℝ F z ≠ 0) :
    Nonempty (Transverse F) := by
  obtain ⟨X,hs,hp,hg⟩ := smooth_direction h hd
  have hi : Invariant (fun z => fderiv ℝ F z (X z)) := by
    intro x y he
    dsimp only
    rw [hp _ _ he,slope_invariant h _ _ he]
  obtain ⟨ε,hε,hl⟩ := hi.lower ((h.smooth.continuous_fderiv (by simp)).clm_apply hs.continuous) hg
  obtain ⟨M,hM⟩ := hp.bound hs.continuous
  obtain ⟨flow⟩ := Evolutions.smooth_flow_of_bound hs hM
  exact ⟨⟨X,hs,hp,ε,hε,hl,flow⟩⟩

end Cut.Primitive

end StationaryEnds.RiemannianAppendix
