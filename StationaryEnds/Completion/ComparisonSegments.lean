module

public import StationaryEnds.Completion.ComparisonMetric

/-!
# A jointly C¹ family of short geodesics specified by their endpoints
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison.LocalDistance

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open scoped ContDiff

set_option maxSynthPendingDepth 7

theorem J_start (v : VProfile) : J v start = 0 := by
  rw [J,primitive_apply]
  exact intervalIntegral.integral_same

theorem J_flat (v : Point) : J (flat v) finish = v := by
  change (∫ _t in (0:ℝ)..1, v) = v
  simp

theorem J_correct (v : VProfile) : J (correct v) finish = 0 := by
  change J (J v - flat (J (J v) finish)) finish = 0
  rw [map_sub,ContinuousMap.sub_apply,J_flat,sub_self]

def path (V : Pair → VProfile) (p : Pair) (t : ℝ) : Point :=
  p.1 + ∫ s in (0:ℝ)..t, clipped zero_le_one (V p) s

def speed (V : Pair → VProfile) (p : Pair) (t : ℝ) : Point :=
  clipped zero_le_one (V p) t

theorem path_apply (V : Pair → VProfile) (p : Pair) (t : Time) :
    path V p t.1 = p.1 + J (V p) t := rfl

theorem speed_apply (V : Pair → VProfile) (p : Pair) (t : Time) :
    speed V p t.1 = V p t := by
  rw [speed,clipped,projIcc_of_mem _ t.2]

def integral (v : VProfile) (t : ℝ) : Point :=
  ∫ s in (0:ℝ)..t, clipped zero_le_one v s

theorem integral_deriv (v : VProfile) (t : ℝ) :
    HasDerivAt (integral v) (clipped zero_le_one v t) t := by
  have hc := continuous_clipped zero_le_one v
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem path_deriv (V : Pair → VProfile) (p : Pair) (t : ℝ) :
    HasDerivAt (path V p) (speed V p t) t :=
  (integral_deriv _ _).const_add _

theorem path_c1 (V : Pair → VProfile) (p : Pair) :
    ContDiff ℝ 1 (path V p) :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (path_deriv V p t).differentiableAt,
    by rw [show deriv (path V p) = speed V p from funext fun t => (path_deriv _ _ t).deriv]
       exact continuous_clipped _ _⟩

theorem path_start (V : Pair → VProfile) (p : Pair) : path V p 0 = p.1 := by
  simp [path]

variable {f : C(Pair,Point)} {V : Pair → VProfile} {p : Pair} {g : Point → Form}

def profileEq (f : C(Pair,Point)) (V : Pair → VProfile) (p : Pair) :=
  V p = flat (p.2 - p.1) + correct (force f (p.1,V p))

theorem profileEq.finish (h : profileEq f V p) : path V p 1 = p.2 := by
  unfold profileEq at h
  rw [path_apply V p LocalDistance.finish,h,map_add,ContinuousMap.add_apply,J_correct,J_flat]
  abel

theorem phasePath_pair (V : Pair → VProfile) (p : Pair) (t : Time) :
    phasePath (p.1,V p) t = (path V p t.1,speed V p t.1) := by
  rw [speed_apply,phasePath_apply,path_apply]

theorem profileEq.speed_deriv (h : profileEq f V p) (t : ℝ) (ht : t ∈ Time) :
    HasDerivWithinAt (speed V p) (f (path V p t,speed V p t)) Time t := by
  let w := force f (p.1,V p)
  let c := p.2 - p.1 - J (J w) LocalDistance.finish
  have he (s : ℝ) (hs : s ∈ Time) : speed V p s = c + integral w s := by
    unfold profileEq at h
    rw [speed_apply V p ⟨s,hs⟩,h]
    change (p.2-p.1) + (J w ⟨s,hs⟩ - J (J w) LocalDistance.finish) =
      p.2 - p.1 - J (J w) LocalDistance.finish + J w ⟨s,hs⟩
    abel
  have hh : clipped zero_le_one w t = f (path V p t,speed V p t) := by
    rw [clipped,projIcc_of_mem _ ht]
    exact congrArg f (phasePath_pair V p ⟨t,ht⟩)
  rw [← hh]
  exact ((integral_deriv w t).const_add c).hasDerivWithinAt.congr he (he t ht)

variable {x : Point}

theorem near_path (h : ContinuousAt V (x,x)) (hz : V (x,x) = 0)
    {P : Pair → Prop} (hP : ∀ᶠ z in 𝓝 (x,(0:Point)), P z) :
    ∀ᶠ p in 𝓝 (x,x), ∀ t ∈ Time, P (path V p t,speed V p t) := by
  let R (p : Pair) := phasePath (p.1,V p)
  have hc : ContinuousAt R (x,x) :=
    phasePath.continuous.continuousAt.comp (continuousAt_fst.prodMk_nhds h)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hP
  filter_upwards [hc.eventually (ball_mem_nhds _ hr)] with p hp
  intro t ht
  apply hb
  have eq : R (x,x) ⟨t,ht⟩ = (x,0) := by simp [R,hz,phasePath_apply]
  rw [← eq,← phasePath_pair V p ⟨t,ht⟩]
  exact (ContinuousMap.dist_apply_le_dist (f:=R p) (g:=R (x,x)) ⟨t,ht⟩).trans_lt hp

structure Segment (g : Point → Form) (V : Pair → VProfile) (p : Pair) : Prop where
  smooth : ContDiffAt ℝ 1 V p
  finish : path V p 1 = p.2
  regular : ∀ t ∈ Time, Regular g (path V p t)
  ode : ∀ t ∈ Time, HasDerivWithinAt (speed V p)
    (acceleration g (path V p t,speed V p t)) Time t

theorem segments (h : ∀ᶠ y in 𝓝 x, Regular g y) :
    ∃ V : Pair → VProfile, (∀ᶠ y in 𝓝 x, V (y,y) = 0) ∧
      HasFDerivAt V ((ContinuousLinearMap.snd ℝ Point VProfile).comp datum) (x,x) ∧
      ∀ᶠ p in 𝓝 (x,x), Segment g V p := by
  obtain ⟨f,h₁,h₂,h₃,h₄⟩ := h.self_of_nhds.local_acceleration
  obtain ⟨V,hz,hs,hd,hzero,he⟩ := solve_profiles h₁ h₂ h₃
  have hh := near_path hs.continuousAt hz
    (h₄.and (continuous_fst.continuousAt.eventually h))
  have ht : Tendsto (fun y : Point => (y,(0:Point))) (𝓝 x) (𝓝 (x,0)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  refine ⟨V,?_,hd,?_⟩
  · filter_upwards [hzero,ht.eventually h₄] with y h₅ h₆
    exact h₅ (h₆.trans (acceleration_zero _ _))
  filter_upwards [he,hs.eventually (by norm_num),hh] with p hp hs' ht
  change profileEq f V p at hp
  refine ⟨hs',hp.finish,fun t h => (ht t h).2,?_⟩
  intro t h
  rw [← (ht t h).1]
  exact hp.speed_deriv t h

theorem Segment.regLeft (h : Segment g V p) : Regular g p.1 := by
  simpa only [path_start] using h.regular 0 (left_mem_Icc.mpr zero_le_one)

theorem Segment.regRight (h : Segment g V p) : Regular g p.2 := by
  simpa only [h.finish] using h.regular 1 (right_mem_Icc.mpr zero_le_one)

theorem constant_time {u : ℝ → ℝ}
    (h : ∀ t ∈ Time, HasDerivWithinAt u 0 Time t) {s t : ℝ}
    (hs : s ∈ Time) (ht : t ∈ Time) : u s = u t :=
  (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := u) (fun a ha => (h a ha).differentiableWithinAt)
    (fun a ha => by
      rw [(h a ha).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one a ha)]
      simp) hs ht

theorem Segment.pair_deriv (h : Segment g V p) {t : ℝ} (ht : t ∈ Time)
    {W : ℝ → Point} {w : Point} (hW : HasDerivWithinAt W w Time t) :
    HasDerivWithinAt (fun s => g (path V p s) (speed V p s) (W s))
      ((1/2:ℝ) * fderiv ℝ g (path V p t) (W t) (speed V p t) (speed V p t) +
        g (path V p t) (speed V p t) w) Time t := by
  have hc := ((h.regular _ ht).smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hd := (hc.comp_hasDerivAt t (path_deriv V p t)).hasDerivWithinAt (s := Time)
  refine ((hd.clm_apply (h.ode _ ht)).clm_apply hW).congr_deriv ?_
  rw [add_apply,Function.comp_apply,(h.regular _ ht).acceleration_pair]
  ring

def action (g : Point → Form) (V : Pair → VProfile) (p : Pair) :=
  g p.1 (speed V p 0) (speed V p 0)

theorem Segment.energy (h : Segment g V p) (t : ℝ) (ht : t ∈ Time) :
    g (path V p t) (speed V p t) (speed V p t) = action g V p := by
  have hz (s : ℝ) (hs : s ∈ Time) :
      HasDerivWithinAt (fun u => g (path V p u) (speed V p u) (speed V p u)) 0 Time s := by
    refine (h.pair_deriv hs (h.ode _ hs)).congr_deriv ?_
    rw [(h.regular _ hs).symm,(h.regular _ hs).acceleration_pair]
    ring
  simpa only [path_start,action] using constant_time hz ht (left_mem_Icc.mpr zero_le_one)

end StationaryEnds.Comparison.LocalDistance
