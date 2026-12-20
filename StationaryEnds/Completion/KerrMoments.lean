module

public import StationaryEnds.Completion.KerrModes

/-!
# The full Kerr moment tensors

The calculation takes place in the regular Cartesian chart. The STF projections of the actual coordinate Geroch–Hansen tensors agree with the mass and current lists at every rank.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Hansen Full4D

variable {g g' i i' : Point → Eikonal.Mat} {f f' : Profile} {m : ℕ}

theorem derivative_congr {U V : TField m}
    (hg : g =ᶠ[𝓝 0] g') (hi : i =ᶠ[𝓝 0] i')
    (hu : ∀ j, U j =ᶠ[𝓝 0] V j) (j : Fin (m+1) → Fin 3) :
    covDeriv g i U j =ᶠ[𝓝 0] covDeriv g' i' V j := by
  have hh : ∀ᶠ x in 𝓝 (0:Point), ∀ k, U k x = V k x := eventually_all.mpr hu
  filter_upwards [hg.eventually_nhds,hi.eventually_nhds,hh.eventually_nhds] with x hx hy hz
  have he (k) : U k =ᶠ[𝓝 x] V k := hz.mono fun _ h => h k
  simp only [covDeriv,pd_congr (he _),(christoffel_congr hx hy _ _ _).self_of_nhds,hz.self_of_nhds]

theorem tensor_congr (hg : g =ᶠ[𝓝 0] g') (hi : i =ᶠ[𝓝 0] i') (hf : f =ᶠ[𝓝 0] f')
    (n : ℕ) (j : Fin n → Fin 3) :
    ghTensor g i f n j =ᶠ[𝓝 0] ghTensor g' i' f' n j := by
  induction n using Nat.twoStepInduction with
  | zero => exact hf
  | one => exact derivative_congr (U:=fun _ => f) (V:=fun _ => f') hg hi (fun _ => hf) _
  | more n ih ik =>
    filter_upwards [hg.eventually_nhds,hi.eventually_nhds,derivative_congr hg hi ik j,
      ih (Fin.tail (Fin.tail j))] with x hx hy hd he
    simp only [ghTensor,ricciMul,tfRicci,scalarCurv,hd,he,
      ricci_congr hx hy,hx.self_of_nhds,hy.self_of_nhds]

theorem moment_congr (hg : g =ᶠ[𝓝 0] g') (hi : i =ᶠ[𝓝 0] i') (hf : f =ᶠ[𝓝 0] f')
    (n : ℕ) : ghMoment g i f n = ghMoment g' i' f' n := by
  unfold ghMoment
  congr 1
  ext j
  exact (tensor_congr hg hi hf n j).eq_of_nhds

theorem mode_moment {μ a p q : ℝ} {n : ℕ} (hf : AnalyticAt ℝ f 0)
    (h : TraceEq (contracted μ a f n) (mode a n p q)) :
    ghMoment (canonical μ a) (inverse (canonical μ a)) f n = p • axialSTF n := by
  let T := ghTensor (G (radial μ a) (logarithm μ a) 1)
    (I (radial μ a) (logarithm μ a) 1) f n
  let A := fun x => oscillation a p q x / (denom a x)^n
  have ht (j) : AnalyticAt ℝ (T j) 0 :=
    ((Good.data (regular μ a)).moment (constant_regular hf) n j).slice
  have ha : AnalyticAt ℝ A 0 := (oscillation_an _ _ _ _).div
    ((analytic_denom _ _).pow n) (by simp)
  have hm : TraceEq (cfun T) (fun x => (x 2)^n * A x) := by
    refine h.congr EventuallyEq.rfl ?_
    filter_upwards with x
    unfold mode axial A
    rw [div_pow]
    ring
  rw [moment_congr (metric_germ μ a) (inverse_germ μ a) (EventuallyEq.refl _ _) n]
  rw [show p • axialSTF n = A 0 • axialSTF n by simp [A,oscillation]]
  exact axial_projection ht ha hm

/-- Appendix B. The actual compact Kerr fields have precisely
the required Geroch–Hansen tensors in the standard Cartesian frame. -/
theorem canonical_moments (μ a : ℝ) (n : ℕ) :
    ghMoment (canonical μ a) (inverse (canonical μ a)) (mass μ a) n = (μ * kerrMs a n) • axialSTF n ∧
    ghMoment (canonical μ a) (inverse (canonical μ a)) (current μ a) n = (μ * kerrJs a n) • axialSTF n :=
  ⟨mode_moment (mass_trace μ a).left (mass_mode_trace μ a n),
    mode_moment (current_trace μ a).left (spin_mode_trace μ a n)⟩

end

end StationaryEnds.Kerr
