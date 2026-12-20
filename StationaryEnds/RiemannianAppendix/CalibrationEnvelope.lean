module

public import StationaryEnds.RiemannianAppendix.CalibrationArc

/-!
# Optimal Lipschitz circle maps in an integral class

The sharp constant is the supremum of the winding-to-length ratios.
A directed distance envelope attains it without regularity assumptions.
Its correction from the original phase is a single-valued continuous
function. This keeps track of all periods, including on restrictions.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {P : Type*} [MetricSpace P] {F : C(P,Circle)} {M : ℝ}

def rates (F : C(P,Circle)) :=
  {m : ℝ | ∃ x d r, 0 < d ∧ Way F x x d r ∧ m = r / d}

def optimum (F : C(P,Circle)) := sSup (rates F)

theorem rates_zero (F : C(P,Circle)) (x : P) : 0 ∈ rates F := by
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (F x)
  have A : Arc F 1 (fun _ => x) (fun _ => r) :=
    ⟨zero_le_one,fun s _ t _ => by simp,
      continuousOn_const,fun _ _ => hr⟩
  exact ⟨x,1,r-r,one_pos,A.way,by ring⟩

theorem way_zero {x y : P} {r : ℝ} (h : Way F x y 0 r) : r = 0 := by
  obtain ⟨p,u,A,-,-,rfl⟩ := arc_of_way F.continuous h
  have hu : Lift p F (fun _ => u 0) 0 1 := by
    refine ⟨continuousOn_const,fun t ht => ?_⟩
    have he : p t = p 0 := dist_le_zero.mp (by
      simpa using A.speed _ ht _ (left_mem_Icc.mpr zero_le_one))
    rw [he]
    exact A.lift.coe _ (left_mem_Icc.mpr zero_le_one)
  rw [A.lift.diff_eq hu zero_le_one,sub_self]

variable [CompactSpace P]

theorem rates_bdd (F : C(P,Circle)) : BddAbove (rates F) := by
  obtain ⟨m,-,hm⟩ := Arc.bound F
  refine ⟨m,?_⟩
  rintro _ ⟨x,d,r,hd,h,rfl⟩
  obtain ⟨p,u,A,h₁,h₂,rfl⟩ := arc_of_way F.continuous h
  exact (div_le_iff₀ hd).mpr (hm A (h₁.trans h₂.symm))

theorem optimum_nonneg (F : C(P,Circle)) (x : P) : 0 ≤ optimum F :=
  le_csSup (rates_bdd _) (rates_zero _ x)

theorem optimum_bound {x : P} {d r : ℝ} (h : Way F x x d r) :
    r ≤ optimum F * d := by
  rcases eq_or_lt_of_le h.1 with h₀ | h₀
  · subst d; rw [way_zero h,mul_zero]
  exact (div_le_iff₀ h₀).mp (le_csSup (rates_bdd _) ⟨x,d,r,h₀,h,rfl⟩)

theorem winding_bound (F : C(P,Circle)) (γ : RectLoop P) :
    |(winding F γ : ℝ)| ≤ optimum F * γ.length := by
  obtain ⟨u,hu⟩ := Lift.exists_lift γ.continuous F.continuous
  have h : Way F (γ.path 0) (γ.path 0) γ.length (u 1-u 0) :=
    ⟨ENNReal.toReal_nonneg,γ.path,u,γ.continuous,rfl,γ.closed.symm,
      le_of_eq (ENNReal.ofReal_toReal γ.finite).symm,hu,rfl⟩
  rw [winding_eq F γ hu]
  exact abs_le'.mpr ⟨optimum_bound h,optimum_bound h.symm⟩

theorem optimum_pos (F : C(P,Circle)) {γ : RectLoop P} (h : winding F γ ≠ 0) :
    0 < optimum F := by
  have hp := (abs_pos.mpr (show (winding F γ : ℝ) ≠ 0 by exact_mod_cast h)).trans_le
    (winding_bound F γ)
  exact pos_of_mul_pos_left hp (show 0 ≤ γ.length from ENNReal.toReal_nonneg)

def costs (F : C(P,Circle)) (o x : P) :=
  {z : ℝ | ∃ d r, Way F o x d r ∧ z = optimum F * d - r}

def correction (F : C(P,Circle)) (o x : P) := sInf (costs F o x)

omit [CompactSpace P] in
theorem costs_nonempty (H : HasMinimizers P) (F : C(P,Circle)) (o x : P) :
    (costs F o x).Nonempty := by
  obtain ⟨r,h⟩ := H.way F o x
  exact ⟨_,_,_,h,rfl⟩

theorem costs_bdd (H : HasMinimizers P) (F : C(P,Circle)) (o x : P) :
    BddBelow (costs F o x) := by
  obtain ⟨r,h⟩ := H.way F x o
  refine ⟨r - optimum F * dist x o,?_⟩
  rintro _ ⟨d,r',h',rfl⟩
  linarith [optimum_bound (h'.trans h)]

theorem correction_le (H : HasMinimizers P) (F : C(P,Circle)) (o : P)
    {x y : P} {d r : ℝ} (h : Way F x y d r) :
    r + correction F o y - correction F o x ≤ optimum F * d := by
  have hlow : correction F o y - (optimum F * d - r) ≤ correction F o x := by
    apply le_csInf (costs_nonempty H _ _ _)
    rintro _ ⟨d',r',h',rfl⟩
    have hi : correction F o y ≤ optimum F * (d'+d) - (r'+r) :=
      csInf_le (costs_bdd H _ _ _) ⟨_,_,h'.trans h,rfl⟩
    linarith
  linarith

theorem correction_bound (H : HasMinimizers P) (F : C(P,Circle)) (o : P)
    {x y : P} {d r : ℝ} (h : Way F x y d r) :
    |r + correction F o y - correction F o x| ≤ optimum F * d := by
  exact abs_le'.mpr ⟨correction_le H F o h,by linarith [correction_le H F o h.symm]⟩

theorem correction_continuous (H : HasMinimizers P) (F : C(P,Circle)) (o : P) :
    Continuous (correction F o) := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous)
    ((1:ℝ)/2) (by norm_num)
  refine continuous_iff_continuousAt.mpr (fun x => tendsto_iff_dist_tendsto_zero.mpr ?_)
  have he : Tendsto (fun y => optimum F * dist x y + dist (F y) (F x)) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y => optimum F * dist x y + dist (F y) (F x)) := by fun_prop
    simpa using hc.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun y => dist_nonneg) ?_ he
  filter_upwards [ball_mem_nhds x hδ] with y hy
  obtain ⟨r,hr⟩ := H.way F x y
  obtain ⟨p,u,A,hx,hy',rfl⟩ := arc_of_way F.continuous hr
  have hl := A.small h (by simpa [dist_comm,mem_ball] using hy)
  rw [Real.dist_eq,dist_eq_norm (F y),← hr.endpoints,
    (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by simpa using hl.le)]
  have ht := abs_le.mp (correction_bound H F o hr)
  rw [abs_le]
  constructor <;> linarith [le_abs_self (u 1-u 0),neg_le_abs (u 1-u 0)]

omit [CompactSpace P] in
theorem coe_cont : Continuous (fun x : ℝ => (x : Circle)) :=
  AddCircle.continuous_mk' _

def adjusted (F : C(P,Circle)) (w : C(P,ℝ)) : C(P,Circle) :=
  ⟨fun x => F x + w x,F.continuous.add (coe_cont.comp w.continuous)⟩

omit [CompactSpace P] in
theorem adjusted_lift {p : ℝ → P} {u : ℝ → ℝ} (h : Lift p F u 0 1)
    (hp : ContinuousOn p (Icc 0 1)) (w : C(P,ℝ)) :
    Lift p (adjusted F w) (fun t => u t + w (p t)) 0 1 := by
  refine ⟨h.cont.add (w.continuous.comp_continuousOn hp),fun t ht => ?_⟩
  rw [AddCircle.coe_add,h.coe _ ht]
  rfl

omit [CompactSpace P] in
theorem adjusted_winding (F : C(P,Circle)) (w : C(P,ℝ)) (γ : RectLoop P) :
    winding (adjusted F w) γ = winding F γ := by
  obtain ⟨u,h⟩ := Lift.exists_lift γ.continuous F.continuous
  apply Int.cast_injective (α := ℝ)
  rw [winding_eq _ _ (adjusted_lift h γ.continuous _),winding_eq _ _ h,γ.closed]
  ring


/-- Every lifted increment is bounded by the cost of its path. -/
def Tight (F : C(P,Circle)) (M : ℝ) : Prop :=
  ∀ ⦃x y d r⦄, Way F x y d r → |r| ≤ M*d

omit [CompactSpace P] in
theorem Tight.bound_dist {F : C(P,Circle)} (h : Tight F M) (H : HasMinimizers P) (x y : P) :
    dist (F x) (F y) ≤ M * dist x y := by
  obtain ⟨r,hr⟩ := H.way F x y
  rw [dist_comm (F x),dist_eq_norm,← hr.endpoints,AddCircle.norm_eq]
  exact le_trans (by simpa using round_le r 0) (h hr)

omit [CompactSpace P] in
theorem Tight.lift_bound {F : C(P,Circle)} (h : Tight F M)
    {d : ℝ} {p : ℝ → P} {u : ℝ → ℝ} (A : Arc F d p u)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist (u s) (u t) ≤ M * d * dist s t := by
  rw [Real.dist_eq,Real.dist_eq,mul_assoc]
  rcases le_total s t with e|e
  · rw [abs_sub_comm,abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr e)]
    exact h (A.part_way hs.1 e ht.2)
  rw [abs_of_nonneg (sub_nonneg.mpr e)]
  exact h (A.part_way ht.1 e hs.2)

theorem optimal (H : HasMinimizers P) (F : C(P,Circle)) (o : P) :
    ∃ w : C(P,ℝ), Tight (adjusted F w) (optimum F) := by
  let w : C(P,ℝ) := ⟨correction F o,correction_continuous H F o⟩
  refine ⟨w,?_⟩
  rintro x y d r ⟨hd,p,v,hp,rfl,rfl,hp',hv,rfl⟩
  obtain ⟨u,hu⟩ := Lift.exists_lift hp F.continuous
  rw [hv.diff_eq (adjusted_lift hu hp w) zero_le_one]
  have he := correction_bound H F o
    (show Way F (p 0) (p 1) d (u 1 - u 0) from ⟨hd,p,u,hp,rfl,rfl,hp',hu,rfl⟩)
  rw [show u 1 + w (p 1) - (u 0 + w (p 0)) = u 1-u 0 + w (p 1) - w (p 0) by ring]
  exact he

end StationaryEnds.RiemannianAppendix.Cut.Calibration
