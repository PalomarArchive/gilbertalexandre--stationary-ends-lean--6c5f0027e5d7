module

public import StationaryEnds.RiemannianAppendix.SpinTransport

/-!
# Antipodal symmetry away from a crossing

At the crossing use a common transverse field on both sides.
Away from it the chord changes sign under interchange of its ends,
so the two area contributions agree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

variable {n : Plane → E3} {a b : ℝ}

def mirror : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma mirror_eq (s t : ℝ) : mirror (s,t) = (s,-t) := rfl

def Reflected (n : Plane → E3) (a b : ℝ) : Prop :=
  ∀ z ∈ band a b, ∀ᶠ w in 𝓝 z, n (mirror w) = -n w

lemma Reflected.area (h : Reflected n a b) (hn : Differentiable ℝ n)
    {t : ℝ} (ht : t ∈ Icc a b) : areaFn n (-t) = areaFn n t := by
  apply intervalIntegral.integral_congr
  intro s _
  have he : n ∘ mirror =ᶠ[𝓝 (s,t)] -n := h _ ht
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hn _) mirror.differentiable.differentiableAt,mirror.fderiv,
    fderiv_neg] at hd
  have h₁ := congrArg (fun L : Plane →L[ℝ] E3 => L (1,0)) hd
  have h₂ := congrArg (fun L : Plane →L[ℝ] E3 => L (0,1)) hd
  simp only [ContinuousLinearMap.comp_apply,mirror_eq,neg_apply,neg_zero,
    show ((0:ℝ),(-1:ℝ)) = -((0:ℝ),1) by simp,map_neg,neg_inj] at h₁ h₂

  have hc : n (s,-t) = -n (s,t) := he.self_of_nhds
  change omega n (s,-t) (1,0) (0,1) = omega n (s,t) (1,0) (0,1)
  rw [omega,omega,hc,h₁,h₂]
  simp [det3]
  ring

lemma Reflected.swept (h : Reflected n a b) (hn : Differentiable ℝ n)
    (hab : a ≤ b) : Spin.swept n (-b) (-a) = Spin.swept n a b := by
  unfold Spin.swept
  rw [← intervalIntegral.integral_comp_neg (areaFn n)]
  exact intervalIntegral.integral_congr fun t ht =>
    h.area hn (by rwa [uIcc_of_le hab] at ht)

lemma adapt_neg (u v : E3) : adapt (-u) v = adapt u v := by
  simp [adapt,projectOut,inner_neg_left]

lemma period_neg_axis (n m : ℝ → E3) : period (-n) m = -period n m := by
  unfold period alpha
  simp only [Pi.neg_apply,cross_eq,map_neg,neg_mul,inner_neg_left,intervalIntegral.integral_neg]

variable {M : ℝ → E3} {k : ℤ}

lemma transverse_edge (hu : ∀ z, ‖n z‖ = 1) (hn : ContDiff ℝ 2 n)
    (hp : Function.Periodic n (1,0))
    (ha : 0 ≤ a) (hm : ContDiff ℝ 2 M) (hp' : Function.Periodic M 1)
    (hf : row n (-a) = -row n a)
    (ht : ∀ z ∈ band (-a) a, projectOut (n z) (M z.1) ≠ 0)
    (hk : Monodromy (row n 0) (fun s => adapt (n (s,0)) (M s)) k) :
    ∃ A : Edge n a k, swept n (-a) a = 2 * period (row n a) A.m := by
  let m := fun z : Plane => adapt (n z) (M z.1)
  have hi : ContDiff ℝ 2 (fun z : Plane => M z.1) := hm.comp contDiff_fst
  have hs (z : Plane) (hz : z ∈ band (-a) a) : ContDiffAt ℝ 2 m z :=
    smooth_adapt (by simp) hn.contDiffAt hi.contDiffAt (ht z hz)

  have hmp : Function.Periodic m (1,0) := fun z => by
    unfold m
    rw [hp,Prod.fst_add,hp']
  have hg (z : Plane) (hz : z ∈ band (-a) a) :
      ∀ᶠ w in 𝓝 z, Pair (n w) (m w) :=
    adapt_nearby (Eventually.of_forall hu) hn.continuous.continuousAt hi.continuous.continuousAt
      (ht z hz)
  have h₀ : row m (-a) = row m a := by
    ext1 s
    have he : n (s,-a) = -n (s,a) := congrFun hf s
    simp [row,m,he,adapt_neg]
  have h₁ : Monodromy (row n 0) (row m 0) k := hk
  have hsub : band 0 a ⊆ band (-a) a :=
    fun _ h => ⟨(neg_nonpos.mpr ha).trans h.1,h.2⟩
  have h₂ := h₁.transport ha hn.continuous.continuousOn
    (fun z hz => (hs z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => (hg z (hsub hz)).self_of_nhds) hp hmp
  have hle : -a ≤ a := (neg_nonpos.mpr ha).trans ha
  refine ⟨⟨row m a,smooth_row (fun s => hs (s,a) (right_mem_Icc.mpr hle)),
    row_periodic hmp _,h₂⟩,?_⟩
  rw [swept_eq hle (hn.of_le (by simp)) hp hmp hs hg,h₀,hf,period_neg_axis]
  change _ = 2 * period (row n a) (row m a)
  ring

theorem reflected_parity (hu : ∀ z, ‖n z‖ = 1) (hn : ContDiff ℝ 2 n)
    (hp : Function.Periodic n (1,0))
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : ContDiff ℝ 2 M) (hp' : Function.Periodic M 1)
    (hf : Reflected n a b)
    (ht : ∀ z ∈ band (-a) a, projectOut (n z) (M z.1) ≠ 0)
    (hk : Monodromy (row n 0) (fun s => adapt (n (s,0)) (M s)) k)
    (hb : ∀ s, n (s+1/2,b) = -n (s,b)) :
    ∃ l : ℤ, swept n (-b) b = -4 * π * l ∧ (-1:ℝ)^l = -(-1:ℝ)^k := by
  have h₀ : row n (-a) = -row n a :=
    funext fun s => (hf (s,a) (left_mem_Icc.mpr hab)).self_of_nhds
  obtain ⟨A,hA⟩ := transverse_edge hu hn hp ha hm hp' h₀ ht hk
  obtain ⟨l,hl,hs⟩ := swept_antipodal A hab hn hu hp hb
  have h₁ : ContDiff ℝ 1 n := hn.of_le (by simp)
  refine ⟨l,?_,hs⟩
  rw [← swept_add h₁ (-b) (-a) b,← swept_add h₁ (-a) a b,
    hf.swept (hn.differentiable (by simp)) hab,hA]
  linarith

end Spin

end StationaryEnds.RiemannianAppendix.Cut
