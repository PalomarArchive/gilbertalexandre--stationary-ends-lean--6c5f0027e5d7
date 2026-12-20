module

public import StationaryEnds.CommonGerms
public import StationaryEnds.GermSharpInverse
public import StationaryEnds.HighestHarmonics

/-!
# Analytic moment realization on the quotient

First remove the trace part of each input with the bounded projection
`1 − inverse ∘ laplace`. The remaining correction is cubic, both in
Taylor order in the Banach space of data and with the corresponding
quadratic Lipschitz estimate. The resulting metric and potentials solve
the radial equations and realize exactly the projected Taylor jets.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Common

open Set Filter Topology
open scoped ContDiff


open Matrix XSpace GermQuotient
open scoped Matrix.Norms.Operator Classical

namespace Germs

abbrev Seeds := Pair (X 2)

def harmonic : X 2 →L[ℝ] X 2 := .id ℝ _ - inverse.comp laplace

lemma harmonic_eq (u : X 2) : harmonic u = u - inverse (laplace u) := rfl

lemma harmonic_laplace (u : X 2) : laplace (harmonic u) = 0 := by
  rw [harmonic_eq,map_sub,laplace_inverse,sub_self]

lemma harmonic_fixed (u : X 2) : harmonic u = u ↔ laplace u = 0 := by
  constructor
  · intro hu
    exact hu ▸ harmonic_laplace u
  intro hu
  rw [harmonic_eq,hu,map_zero,sub_zero]

lemma harmonic_sq (u : X 2) : harmonic (harmonic u) = harmonic u :=
  (harmonic_fixed _).mpr (harmonic_laplace u)

lemma harmonic_jets (u : X 2) (n : ℕ) :
    stfProj n (jet 2 n (harmonic u)) = stfProj n (jet 2 n u) := by
  rw [harmonic_eq,map_sub,map_sub,inverse_jet_zero,sub_zero]

def project : Seeds →L[ℝ] Seeds := harmonic.prodMap harmonic

def liftPair : Pair (X 0) →L[ℝ] Seeds := inverse.prodMap inverse

def corrected (b : Seeds → Seeds) (s : Seeds) := project s + b s

lemma corrected_bound {b : Seeds → Seeds} (hb : Bound 3 b) :
    Bound 1 (corrected b) :=
  (Bound.one (f := project) (project.analyticAt 0) (map_zero _)).add (hb.shrink (by decide))

theorem correction_derivative {b : Seeds → Seeds} (hb : Bound 3 b) :
    HasFDerivAt (corrected b) project 0 := by
  have hd := (project.hasFDerivAt).add (hb.shrink (by decide : 2 ≤ 3)).quadratic
  rw [add_zero] at hd
  exact hd

lemma solve_cubic {f : Seeds → Pair (X 0)} (hf : Bound 3 f) :
    ∃ b : Seeds → Seeds, Bound 3 b ∧ ∀ᶠ s in 𝓝 0, b s = liftPair (f (corrected b s)) := by
  let P := fun y : Seeds × Seeds => liftPair (f (project y.1 + y.2))
  have hid : Bound 1 (fun y : Seeds × Seeds => y) := Bound.one analyticAt_id rfl
  have hp : Bound 3 P := (hf.comp ((hid.fst.clm project).add hid.snd)).clm liftPair
  obtain ⟨b,hb,he⟩ := analytic_fixed (hp.shrink (by decide))
  have hi : Bound 1 (fun y : Seeds => y) := Bound.one analyticAt_id rfl
  refine ⟨b,(hp.comp (hi.pair (hb.shrink (by decide)))).congr he,?_⟩
  exact he.mono fun _ h => h.symm

open Unrestricted CoordinateHansen

abbrev potential := functions.pot
abbrev metric (a : Inner (X 1)) := functions.mat (scale.g a)

lemma pot_value (f : X 2) {x : Point} (hx : x ∈ openCube) :
    potential f x = value f x :=
  (down_eq hx (scale.up f)).trans (value_inc (by decide : 1 ≤ 2) f x)

lemma analytic_pot (f : X 2) : AnalyticOnNhd ℝ (potential f) openCube := by
  intro x hx
  apply (analytic_value f _ hx).congr
  filter_upwards [openCube_mem_nhds hx] with y hy
  exact (pot_value f hy).symm

lemma analytic_ev (f : X 1) :
    AnalyticOnNhd ℝ (fun y => functions.ev₁ y f) openCube :=
  fun _ hx => (analytic_value f _ hx).congr (ev_near hx f).symm

lemma shift_order (a : Inner (X 1)) (i j : I) :
    IsO (fun y => metric a y i j - (1:Mat ℝ) i j) 2 := by
  have hc (f : X 1) := isO_zero_of_continuousAt
    (analytic_ev f 0 zero_mem_openCube).continuousAt
  have hh := (isO_sqR.mul (hc (scale.L (a.1 i j)))).add
    ((hc (scale.L a.2)).mul ((isO_coord i).mul (isO_coord j)))
  refine hh.congr ?_
  filter_upwards [openCube_mem_nhds zero_mem_openCube] with x hx
  change _ = functions.ev₁ x ((1 : Mat (X 1)) i j +
    (scale.s * scale.L (a.1 i j) + scale.L a.2 * (scale.x i * scale.x j))) - _
  have h1 : functions.ev₁ x ((1:Mat (X 1)) i j) = (1:Mat ℝ) i j :=
    congrArg (fun G => G i j) (functions.one_mat x)
  rw [map_add,h1,map_add,map_mul,map_mul,map_mul,functions.sq hx,
    functions.coord₁ hx,functions.coord₁ hx]
  ring

variable {a : Seeds → Inner (X 1)} {u : Seeds}

lemma metric_data (h : ∀ x ∈ openCube, functions.SolutionAt u a x) :
    Highest.MetricData (metric (a u)) (potential u.1) (potential u.2) :=
  ⟨fun i j => analytic_ev (scale.g (a u) i j) 0 zero_mem_openCube,
   analytic_pot _ 0 zero_mem_openCube,analytic_pot _ 0 zero_mem_openCube,
   shift_order _,(eventually_mem_set.mpr (openCube_mem_nhds zero_mem_openCube)).mono
     fun x hx => (h x hx).metric⟩

lemma solved {f : Pair (X 0)} (s : Seeds) (he : u = project s + liftPair f) :
    laplace u.1 = f.1 ∧ laplace u.2 = f.2 := by
  rw [he]
  change laplace (harmonic s.1 + inverse f.1) = _ ∧
    laplace (harmonic s.2 + inverse f.2) = _
  simp only [map_add,harmonic_laplace,laplace_inverse,zero_add,and_self]

lemma unchanged (d : X 2) (f : X 0) (n : ℕ) :
    stfProj n (taylorTensor n (potential (harmonic d + inverse f))) =
      stfProj n (jet 2 n d) := by
  have he : potential (harmonic d + inverse f) =ᶠ[𝓝 0] value (harmonic d + inverse f) := by
    filter_upwards [openCube_mem_nhds zero_mem_openCube] with x hx
    exact pot_value _ hx
  rw [taylorTensor_congr he,← jet_value,map_add,map_add,inverse_jet_zero,add_zero,harmonic_jets]

lemma lap_eq (u : X 2) : laplace u = scale.lap u := by
  obtain ⟨f,rfl⟩ := proj_surj 2 u
  rw [laplace,descend_proj,lapX_apply,map_sum]
  rfl

lemma potential_eq (h : ∀ x ∈ openCube, functions.SolutionAt u a x) (s : Seeds)
    (he : u = project s + liftPair (scale.source a u)) (x : Point) (hx : x ∈ openCube)
    (v : Point → ℝ) (hv : v ∈ [potential u.1,potential u.2]) :
    covLap (metric (a u)) (fun z => (metric (a u) z)⁻¹) v x =
      functions.linearPart (a u) u x * v x := by
  have hm (f : X 2) (hf : functions.ev x (laplace f) = functions.forcing (a u) u f x) :
      covLap (metric (a u)) (fun z => (metric (a u) z)⁻¹) (potential f) x =
        functions.linearPart (a u) u x * potential f x := by
    rw [lap_eq,← functions.lap hx,Scale.Functions.forcing] at hf
    exact (show ∀ a b c : ℝ, a = b + (a - c) → c = b from by intros; linarith) _ _ _ hf
  obtain ⟨h₁,h₂⟩ := solved s he
  have ht := (h x hx).source
  replace hv : v = potential u.1 ∨ v = potential u.2 := by simpa using hv
  rcases hv with rfl | rfl
  · apply hm
    rw [h₁]
    exact congrArg Prod.fst ht
  · apply hm
    rw [h₂]
    exact congrArg Prod.snd ht

lemma radial (h : ∀ x ∈ openCube, functions.SolutionAt u a x) (s : Seeds)
    (he : u = project s + liftPair (scale.source a u)) :
    IsRadialEESolution (1/4) (metric (a u)) (potential u.1) (potential u.2) := by
  have hd := metric_data h
  have hc : Metric.ball (0:Point) (1/4) ⊆ openCube := by rw [openCube_eq_ball]
  refine ⟨(analytic_pot _).mono hc,(analytic_pot _).mono hc,
    fun i j => (analytic_ev (scale.g (a u) i j)).mono hc,hd.at_zero,?_,?_,
    fun x hx => (h x (hc hx)).positive.isUnit,fun x hx => (h x (hc hx)).gauge,
    fun x hx => (h x (hc hx)).metric,?_⟩
  · intro k i j
    have hz := (isO_iff_jets (analyticAt_pd (hd.analytic_g i j) k)).mp
      (hd.pd_small i j k) 0 (by decide)
    have h₀ := congrArg (fun z => z (fun _ => (0 : Point))) hz
    simpa [iteratedFDeriv_zero_apply] using h₀
  · intro x hx
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (h x (hc hx)).positive.isHermitian.eq
  · intro x hx v hv
    rw [potential_eq h s he x (hc hx) v hv]
    change _ = (_ - _ * ((functions.mat (scale.g (a u)) x)⁻¹ *
      eulerMat (functions.mat (scale.g (a u))) x).trace) * _
    rw [(h x (hc hx)).trace,Scale.Functions.linearPart]
    ring

structure Realization (s u : Seeds) (m : Inner (X 1)) : Prop where
  equations : IsRadialEESolution (1/4) (metric m) (potential u.1) (potential u.2)
  positive : ∀ x ∈ openCube, (metric m x).PosDef
  jets : ∀ n,
    stfProj n (taylorTensor n (potential u.1)) = stfProj n (jet 2 n s.1) ∧
    stfProj n (taylorTensor n (potential u.2)) = stfProj n (jet 2 n s.2)
  moments : ∀ n,
    ghMoment (metric m) (fun x => (metric m x)⁻¹) (potential u.1) n =
      stfProj n (jet 2 n s.1) ∧
    ghMoment (metric m) (fun x => (metric m x)⁻¹) (potential u.2) n =
      stfProj n (jet 2 n s.2)

lemma realization (h : ∀ x ∈ openCube, functions.SolutionAt u a x) (s : Seeds)
    (he : u = project s + liftPair (scale.source a u)) : Realization s u (a u) := by
  have hj (n : ℕ) :
      stfProj n (taylorTensor n (potential u.1)) = stfProj n (jet 2 n s.1) ∧
      stfProj n (taylorTensor n (potential u.2)) = stfProj n (jet 2 n s.2) := by
    rw [he]
    exact ⟨unchanged _ _ _,unchanged _ _ _⟩
  refine ⟨radial h s he,fun x hx => (h x hx).positive,hj,fun n => ?_⟩
  obtain ⟨h₁,h₂⟩ := (Highest.highest (metric_data h)).2.2 n
  exact ⟨h₁.trans (hj n).1,h₂.trans (hj n).2⟩

theorem Realization.unique {s : Seeds} {m : Inner (X 1)} (H : Realization s u m)
    {g : Point → Mat ℝ} {v w : Point → ℝ} (h : IsRadialEESolution (1/4) g v w)
    (hj : ∀ n,
      stfProj n (taylorTensor n v) = stfProj n (jet 2 n s.1) ∧
      stfProj n (taylorTensor n w) = stfProj n (jet 2 n s.2)) :
    ∀ x ∈ openCube, metric m x = g x ∧ potential u.1 x = v x ∧ potential u.2 x = w x := by
  rw [openCube_eq_ball]
  exact analytic_radial_solution_unique H.equations h
    (fun n => (H.jets n).1.trans (hj n).1.symm) (fun n => (H.jets n).2.trans (hj n).2.symm)

/-- The nonlinear inverse to the moment map in quotient coordinates.
The linear projection removes all traces. The potential correction is
cubic and the metric shift quadratic. Both maps are analytic on a common
ball with the corresponding Lipschitz bounds by `Bound.estimates`. -/
theorem analytic_realization :
    ∃ (a : Seeds → Inner (X 1)) (b : Seeds → Seeds),
      Bound 3 b ∧ Bound 2 (fun s => a (corrected b s)) ∧
      Bound 2 (fun s => scale.output a (corrected b s)) ∧
      ∀ᶠ s in 𝓝 0, Realization s (corrected b s) (a (corrected b s)) := by
  obtain ⟨A,hA,ho,hf,he⟩ := common
  obtain ⟨b,hb,hfix⟩ := solve_cubic hf
  have hc := corrected_bound hb
  have ht : Tendsto (corrected b) (𝓝 0) (𝓝 0) :=
    by simpa only [hc.at_zero one_pos] using hc.analytic.continuousAt.tendsto
  refine ⟨A,b,hb,hA.comp hc,ho.comp hc,?_⟩
  filter_upwards [ht.eventually he,hfix] with s hs h
  exact realization hs.2 s (congrArg (project s + ·) h)

end Germs

end StationaryEnds.Common
