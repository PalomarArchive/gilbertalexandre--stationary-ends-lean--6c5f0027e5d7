module

public import StationaryEnds.RiemannianAppendix.RegionDepth

/-!
# One step of smooth splitting along a contraction

Move a pair of local phases a short distance in Euclidean space.
Where both trivializations are available, interpolate the change
of transition phase by its real angle. Away from that overlap
transport only the available component. The formulas agree on
open sets at the two seams.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Stokes.Region

variable {n : ℕ} {R : Region n} {θ : E3 → Circle} {y z : E3 → E3}

/-- The transition angle has local real smooth lifts on a slightly
larger band than the overlap used in the splitting. -/
def Transition (R : Region n) (θ : E3 → Circle) : Prop :=
  ∀ x, |R.depth x| < 3 → SmoothAt θ x

structure Splitting (R : Region n) (θ : E3 → Circle) (y : E3 → E3) where
  f : E3 → Circle
  g : E3 → Circle
  left : ∀ x, R.depth (y x) < 2 → SmoothAt f x
  right : ∀ x, -2 < R.depth (y x) → SmoothAt g x
  eq : ∀ x, |R.depth (y x)| < 2 → f x - g x = θ (y x)

/-- Smallness of one step is required only on the inner band
where the two local choices are being blended. -/
structure Step (R : Region n) (θ : E3 → Circle) (y z : E3 → E3) : Prop where
  first : ContDiff ℝ 2 y
  second : ContDiff ℝ 2 z
  close : ∀ x, |R.depth (z x) - R.depth (y x)| < 1/4
  avoid : ∀ x, |R.depth (y x)| < 3/2 → θ (z x) - θ (y x) ≠ seam

namespace Splitting

variable (S : Splitting R θ y)

def mix (t : ℝ) := smoothTransition ((t + 1) / 2)

theorem mix_smooth : ContDiff ℝ 2 mix :=
  (smoothTransition.contDiff (n := 2)).comp (by fun_prop)

theorem mix_left {t : ℝ} (ht : t ≤ -1) : mix t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem mix_right {t : ℝ} (ht : 1 ≤ t) : mix t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

def blend (z : E3 → E3) (x : E3) : Circle :=
  S.f x + ((mix (R.depth (y x)) * angle (θ (z x) - θ (y x)) : ℝ) : Circle)

def move (z : E3 → E3) (x : E3) : Circle × Circle :=
  if R.depth (y x) < -1 then (S.f x,S.f x - θ (z x))
  else if 1 < R.depth (y x) then (S.g x + θ (z x), S.g x)
  else (S.blend z x, S.blend z x - θ (z x))

theorem move_eq (z : E3 → E3) (x : E3) :
    (S.move z x).1 - (S.move z x).2 = θ (z x) := by
  unfold move
  split_ifs <;> simp

theorem move_middle {x : E3} (hx : |R.depth (y x)| < 3/2) :
    (S.move z x).1 = S.blend z x ∧ (S.move z x).2 = S.blend z x - θ (z x) := by
  have h : (S.move z x).1 = S.blend z x := by
    unfold move
    split_ifs with h₁ h₂
    · simp [blend,mix_left h₁.le]
    · have he := S.eq x (by linarith)
      simp only [blend,mix_right h₂.le,one_mul,angle_coe]
      rw [← he]
      abel
    · rfl
  exact ⟨h,by rw [← h,← S.move_eq z x]; abel⟩

theorem move_left (z : E3 → E3) (hy : Continuous y) {x : E3} (hx : R.depth (y x) < -1) :
    S.move z =ᶠ[𝓝 x] fun a => (S.f a,S.f a - θ (z a)) := by
  have hh : ContinuousAt (R.depth ∘ y) x := by
    exact R.depth_continuous.continuousAt.comp hy.continuousAt
  filter_upwards [hh (gt_mem_nhds hx)] with a ha
  change R.depth (y a) < -1 at ha
  rw [move,ite_eq_left ha]

theorem move_right (z : E3 → E3) (hy : Continuous y) {x : E3} (hx : 1 < R.depth (y x)) :
    S.move z =ᶠ[𝓝 x] fun a => (S.g a + θ (z a),S.g a) := by
  have hh : ContinuousAt (R.depth ∘ y) x := R.depth_continuous.continuousAt.comp hy.continuousAt
  filter_upwards [hh (lt_mem_nhds hx)] with a ha
  change 1 < R.depth (y a) at ha
  rw [move,ite_eq_right (by linarith : ¬ R.depth (y a) < -1),ite_eq_left ha]

theorem blend_smooth (hθ : R.Transition θ) (h : R.Step θ y z)
    {x : E3} (hx : |R.depth (y x)| < 3/2) : SmoothAt (S.blend z) x := by
  have hy : |R.depth (y x)| < 3 := by linarith
  have hz : |R.depth (z x)| < 3 := by
    have h₁ := abs_lt.mp (h.close x)
    have h₂ := abs_lt.mp hx
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have ht := ((hθ _ hz).comp h.second.contDiffAt).sub ((hθ _ hy).comp h.first.contDiffAt)
  have ha := ht.smooth_angle (h.avoid x hx)
  have hm := mix_smooth.contDiffAt.comp x ((R.depth_smooth hy).comp x h.first.contDiffAt)
  have hf := S.left x (by linarith [(abs_lt.mp hx).2])
  exact hf.add (ψ := fun a => ((mix (R.depth (y a)) * angle (θ (z a) - θ (y a)):ℝ):Circle))
    ⟨_,hm.mul ha,Eventually.of_forall fun _ => rfl⟩

theorem move_smooth (hθ : R.Transition θ) (h : R.Step θ y z) (x : E3) :
    (R.depth (z x) < 2 → SmoothAt (fun a => (S.move z a).1) x) ∧
    (-2 < R.depth (z x) → SmoothAt (fun a => (S.move z a).2) x) := by
  have hcl := abs_lt.mp (h.close x)
  by_cases h₀ : R.depth (y x) < -1
  · have he := S.move_left z h.first.continuous h₀
    have hf := S.left x (by linarith)
    refine ⟨fun _ => hf.congr (he.mono fun _ e => (congrArg Prod.fst e).symm),fun hh => ?_⟩
    have hz : |R.depth (z x)| < 3 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (hf.sub ((hθ _ hz).comp h.second.contDiffAt)).congr
      (he.mono fun _ e => (congrArg Prod.snd e).symm)
  by_cases h₁ : 1 < R.depth (y x)
  · have he := S.move_right z h.first.continuous h₁
    have hg := S.right x (by linarith)
    refine ⟨fun hh => ?_,fun _ => hg.congr (he.mono fun _ e => (congrArg Prod.snd e).symm)⟩
    have hz : |R.depth (z x)| < 3 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact (hg.add ((hθ _ hz).comp h.second.contDiffAt)).congr
      (he.mono fun _ e => (congrArg Prod.fst e).symm)
  have hm : |R.depth (y x)| < 3/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hz : |R.depth (z x)| < 3 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hev : ∀ᶠ a in 𝓝 x, |R.depth (y a)| < 3/2 :=
    (R.depth_continuous.comp h.first.continuous).abs.continuousAt (gt_mem_nhds hm)
  have hf := S.blend_smooth hθ h hm
  refine ⟨fun _ => hf.congr ?_,fun _ =>
    (hf.sub ((hθ _ hz).comp h.second.contDiffAt)).congr ?_⟩
  · exact hev.mono fun _ ha => (S.move_middle ha).1.symm
  exact hev.mono fun _ ha => (S.move_middle ha).2.symm

def advance (hθ : R.Transition θ) (h : R.Step θ y z) : R.Splitting θ z where
  f x := (S.move z x).1
  g x := (S.move z x).2
  left x := (S.move_smooth hθ h x).1
  right x := (S.move_smooth hθ h x).2
  eq x _ := S.move_eq z x

end Splitting

end Cut.Stokes.Region

end StationaryEnds.RiemannianAppendix
