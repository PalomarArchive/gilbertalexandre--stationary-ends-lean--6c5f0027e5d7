module

public import StationaryEnds.OrbitEquations

/-!
# The hyperboloid identity and the conservation law `eq:cons` in the flat model

Section 3 of `Stationary-Ends.tex` (lines 216–223) derives, before `Ric_γ = T` is imposed, two
consequences of the Ernst equation `Δ_γ Y = 2λ Y` for `Y = (Z_M, Z_J, χ)` on the hyperboloid
`⟨Y, Y⟩₂,₁ = -1/4`, where `T = 2 ⟨dY, dY⟩₂,₁` and `λ = tr_γ T`:

* the **hyperboloid identity** `⟨Y, ΔY - 2λ Y⟩₂,₁ = 0`, from `½ Δ⟨Y, Y⟩ = ⟨Y, ΔY⟩ + ½ λ = 0`;
* the **conservation law** `div_γ (T - ½ λ γ) = 2 ⟨ΔY, dY⟩₂,₁`, which vanishes once `ΔY = 2λ Y`.

This module proves both for a flat base metric `γ = δ` on `ℝⁿ`, for any `C²` map `Y` into a normed
space carrying an arbitrary constant symmetric bilinear form `B` (in particular the Minkowski form
`minkowski21L` of signature `(+, +, -)`), with coordinate derivatives `∂ᵢ f = Df eᵢ` (`pd`) and flat
Laplacian `Σᵢ ∂ᵢ∂ᵢ` (`flatLap`):

* `flat_divergence_identity`: `Σᵢ ∂ᵢ T_{ij} - ½ ∂ⱼ λ = 2 B(ΔY, ∂ⱼY)` (symmetry of the second
  derivative is the only input);
* `hyperboloid_tangent_trace`: on an open set where `B(Y, Y)` is constant, `B(Y, ∂ⱼY) = 0` and
  `2 B(Y, ΔY) + λ = 0`;
* `hyperboloid_identity`: on `B(Y, Y) = -1/4`, `B(Y, ΔY - 2λ Y) = 0`;
* `flat_conservation_law`: on `B(Y, Y) = -1/4` with `ΔY = 2λ Y`, `div (T - ½ λ δ) = 0`;
* `flatLap_clm_comp`: every linear component (such as `χ`, `Z_J` or `B = 2(χ + Z_M)`) of a
  solution of `ΔY = 2λ Y` solves the same scalar equation.

The curved-metric version is in `CurvedConservation`; the contracted Bianchi identity is not
formalized.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology

section FlatConservation

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The coordinate derivative `∂ᵢ f (x) = Df(x) eᵢ` on `ℝⁿ`. -/
noncomputable def pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin n)
    (f : (Fin n → ℝ) → V) (x : Fin n → ℝ) : V :=
  fderiv ℝ f x (Pi.single i 1)

/-- The flat Laplacian `Δ f = Σᵢ ∂ᵢ ∂ᵢ f`. -/
noncomputable def flatLap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin n → ℝ) → V) (x : Fin n → ℝ) : V :=
  ∑ i, pd i (pd i f) x

/-- The stress tensor `T_{ij} = 2 B(∂ᵢY, ∂ⱼY)`. -/
noncomputable def stressT (B : W →L[ℝ] W →L[ℝ] ℝ) (Y : (Fin n → ℝ) → W) (i j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  2 * B (pd i Y x) (pd j Y x)

/-- Its trace `λ = tr T = 2 Σᵢ B(∂ᵢY, ∂ᵢY)`. -/
noncomputable def stressTrace (B : W →L[ℝ] W →L[ℝ] ℝ) (Y : (Fin n → ℝ) → W)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, stressT B Y i i x

theorem hasFDerivAt_pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i : Fin n) :
    HasFDerivAt (pd i f) ((fderiv ℝ (fderiv ℝ f) x).flip (Pi.single i 1)) x := by
  have h := hf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)
  refine h.congr_fderiv ?_
  ext v
  simp

theorem pd_pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (Fin n → ℝ) → V}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (k i : Fin n) :
    pd k (pd i f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single i 1) := by
  rw [pd, (hasFDerivAt_pd hf i).fderiv]
  rfl

theorem fderiv_bil_apply (B : W →L[ℝ] W →L[ℝ] ℝ) {f g : (Fin n → ℝ) → W}
    {f' g' : (Fin n → ℝ) →L[ℝ] W} {x : Fin n → ℝ} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (v : Fin n → ℝ) :
    fderiv ℝ (fun y => B (f y) (g y)) x v = B (f' v) (g x) + B (f x) (g' v) := by
  rw [(B.hasFDerivAt_of_bilinear hf hg).fderiv]
  simp [add_comm]

theorem differentiableAt_fderiv_of_contDiffAt {Y : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hY : ContDiffAt ℝ 2 Y x) : DifferentiableAt ℝ (fderiv ℝ Y) x :=
  (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- **The flat divergence identity** `Σᵢ ∂ᵢ T_{ij} - ½ ∂ⱼ λ = 2 B(ΔY, ∂ⱼY)` of `eq:cons`, for any
symmetric bilinear form `B` and any map `Y` that is `C²` at `x`. -/
theorem flat_divergence_identity {B : W →L[ℝ] W →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    {Y : (Fin n → ℝ) → W} {x : Fin n → ℝ} (hY : ContDiffAt ℝ 2 Y x) (j : Fin n) :
    ∑ i, pd i (stressT B Y i j) x - (1 / 2) * pd j (stressTrace B Y) x =
      2 * B (flatLap Y x) (pd j Y x) := by
  have hD := differentiableAt_fderiv_of_contDiffAt hY
  have hsymm := hY.isSymmSndFDerivAt (n := 2) (by simp)
  set D := fderiv ℝ (fderiv ℝ Y) x with hDdef
  have hpd := hasFDerivAt_pd hD
  have hbil : ∀ i k l : Fin n,
      fderiv ℝ (fun y => B (pd k Y y) (pd l Y y)) x (Pi.single i 1) =
        B (D (Pi.single i 1) (Pi.single k 1)) (pd l Y x) +
          B (pd k Y x) (D (Pi.single i 1) (Pi.single l 1)) := fun i k l => by
    rw [fderiv_bil_apply B (hpd k) (hpd l)]
    rfl
  have hhas : ∀ k l : Fin n, HasFDerivAt (fun y => B (pd k Y y) (pd l Y y))
      (fderiv ℝ (fun y => B (pd k Y y) (pd l Y y)) x) x := fun k l =>
    (B.hasFDerivAt_of_bilinear (hpd k) (hpd l)).differentiableAt.hasFDerivAt
  have hT : ∀ i, pd i (stressT B Y i j) x =
      2 * (B (D (Pi.single i 1) (Pi.single i 1)) (pd j Y x) +
        B (pd i Y x) (D (Pi.single i 1) (Pi.single j 1))) := fun i => by
    have h := (hhas i j).const_mul 2
    rw [pd, show stressT B Y i j = fun y => 2 * B (pd i Y y) (pd j Y y) from rfl, h.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, hbil]
  have hL : pd j (stressTrace B Y) x =
      ∑ i, 2 * (B (D (Pi.single j 1) (Pi.single i 1)) (pd i Y x) +
        B (pd i Y x) (D (Pi.single j 1) (Pi.single i 1))) := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hhas i i).const_mul 2
    rw [pd, show stressTrace B Y = fun y => ∑ i, 2 * B (pd i Y y) (pd i Y y) from rfl, h.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      smul_eq_mul, hbil]
  have hlap : flatLap Y x = ∑ i, D (Pi.single i 1) (Pi.single i 1) := by
    simp only [flatLap, pd_pd hD, hDdef]
  rw [hlap, map_sum, _root_.sum_apply, Finset.mul_sum]
  simp only [hT, hL]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB (D (Pi.single j 1) (Pi.single i 1)) (pd i Y x), hsymm (Pi.single j 1) (Pi.single i 1)]
  ring

/-- **Tangency and trace on a level set**: on an open set where `B(Y, Y)` is constant,
`B(Y, ∂ⱼY) = 0` and `2 B(Y, ΔY) + λ = 0` (`½ Δ⟨Y, Y⟩ = ⟨Y, ΔY⟩ + ½ λ`). -/
theorem hyperboloid_tangent_trace {B : W →L[ℝ] W →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {Y : (Fin n → ℝ) → W} (hY : ContDiffOn ℝ 2 Y U)
    {c : ℝ} (hc : ∀ y ∈ U, B (Y y) (Y y) = c) {x : Fin n → ℝ} (hx : x ∈ U) :
    (∀ j, B (Y x) (pd j Y x) = 0) ∧ 2 * B (Y x) (flatLap Y x) + stressTrace B Y x = 0 := by
  have hYat : ∀ y ∈ U, ContDiffAt ℝ 2 Y y := fun y hy => hY.contDiffAt (hU.mem_nhds hy)
  have hdY : ∀ y ∈ U, HasFDerivAt Y (fderiv ℝ Y y) y := fun y hy =>
    ((hYat y hy).differentiableAt (by norm_num)).hasFDerivAt
  have htan : ∀ y ∈ U, ∀ j, B (Y y) (pd j Y y) = 0 := fun y hy j => by
    have hq : fderiv ℝ (fun z => B (Y z) (Y z)) y = 0 := by
      have he : (fun z => B (Y z) (Y z)) =ᶠ[𝓝 y] fun _ => c :=
        Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hc z hz
      rw [he.fderiv_eq, fderiv_const_apply]
    have h := fderiv_bil_apply B (hdY y hy) (hdY y hy) (Pi.single j 1)
    rw [hq, _root_.zero_apply, hB (fderiv ℝ Y y (Pi.single j 1))] at h
    have : 2 * B (Y y) (pd j Y y) = 0 := by rw [pd]; linarith
    linarith
  refine ⟨htan x hx, ?_⟩
  have hD := differentiableAt_fderiv_of_contDiffAt (hYat x hx)
  have hj : ∀ j, B (pd j Y x) (pd j Y x) + B (Y x) (pd j (pd j Y) x) = 0 := fun j => by
    have hz : fderiv ℝ (fun z => B (Y z) (pd j Y z)) x = 0 := by
      have he : (fun z => B (Y z) (pd j Y z)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => htan z hz j
      rw [he.fderiv_eq, fderiv_const_apply]
    have h := fderiv_bil_apply B (hdY x hx) (hasFDerivAt_pd hD j) (Pi.single j 1)
    rw [hz, _root_.zero_apply] at h
    rw [pd_pd hD]
    exact h.symm
  have hsum := Finset.sum_eq_zero (s := Finset.univ) fun j _ => hj j
  rw [Finset.sum_add_distrib, ← map_sum] at hsum
  simp only [stressTrace, stressT, flatLap]
  rw [← Finset.mul_sum]
  linarith

/-- **The hyperboloid identity** `⟨Y, ΔY - 2λ Y⟩ = 0` on `⟨Y, Y⟩ = -1/4`. -/
theorem hyperboloid_identity {B : W →L[ℝ] W →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {Y : (Fin n → ℝ) → W} (hY : ContDiffOn ℝ 2 Y U)
    (hc : ∀ y ∈ U, B (Y y) (Y y) = -1 / 4) {x : Fin n → ℝ} (hx : x ∈ U) :
    B (Y x) (flatLap Y x - (2 * stressTrace B Y x) • Y x) = 0 := by
  have h := (hyperboloid_tangent_trace hB hU hY hc hx).2
  rw [map_sub, map_smul, smul_eq_mul, hc x hx]
  linarith

/-- **The conservation law** `div (T - ½ λ δ) = 0` of `eq:cons` for solutions of `ΔY = 2λ Y` on
the hyperboloid `⟨Y, Y⟩ = -1/4`, before any Ricci equation is imposed. -/
theorem flat_conservation_law {B : W →L[ℝ] W →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {Y : (Fin n → ℝ) → W} (hY : ContDiffOn ℝ 2 Y U)
    (hc : ∀ y ∈ U, B (Y y) (Y y) = -1 / 4) {x : Fin n → ℝ} (hx : x ∈ U)
    (hharm : flatLap Y x = (2 * stressTrace B Y x) • Y x) (j : Fin n) :
    ∑ i, pd i (stressT B Y i j) x - (1 / 2) * pd j (stressTrace B Y) x = 0 := by
  rw [flat_divergence_identity hB (hY.contDiffAt (hU.mem_nhds hx)) j, hharm, map_smul,
    _root_.smul_apply, smul_eq_mul, (hyperboloid_tangent_trace hB hU hY hc hx).1 j]
  ring

/-- **Linear components** (`χ`, `Z_J`, `B = 2(χ + Z_M)`, …): `Δ(ℓ ∘ Y) = ℓ(ΔY)`, so each solves
`Δ(ℓ ∘ Y) = 2λ (ℓ ∘ Y)` whenever `ΔY = 2λ Y`. -/
theorem flatLap_clm_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℓ : W →L[ℝ] V) {Y : (Fin n → ℝ) → W} {x : Fin n → ℝ} (hY : ContDiffAt ℝ 2 Y x) :
    flatLap (fun y => ℓ (Y y)) x = ℓ (flatLap Y x) := by
  have hD := differentiableAt_fderiv_of_contDiffAt hY
  have hev : ∀ i, pd i (fun y => ℓ (Y y)) =ᶠ[𝓝 x] fun y => ℓ (pd i Y y) := fun i => by
    filter_upwards [hY.eventually (by simp)] with y hy
    rw [pd, pd, fderiv_fun_comp y ℓ.differentiableAt (hy.differentiableAt (by norm_num)),
      ContinuousLinearMap.fderiv]
    rfl
  have hi : ∀ i, pd i (pd i (fun y => ℓ (Y y))) x = ℓ (pd i (pd i Y) x) := fun i => by
    rw [pd, (hev i).fderiv_eq, fderiv_fun_comp x ℓ.differentiableAt
      (hasFDerivAt_pd hD i).differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  simp only [flatLap, hi, map_sum]

/-- `Δ_γ Y = 2λ Y` passes to every linear component. -/
theorem component_equation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℓ : W →L[ℝ] V) {B : W →L[ℝ] W →L[ℝ] ℝ} {Y : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hY : ContDiffAt ℝ 2 Y x) (hharm : flatLap Y x = (2 * stressTrace B Y x) • Y x) :
    flatLap (fun y => ℓ (Y y)) x = (2 * stressTrace B Y x) • ℓ (Y x) := by
  rw [flatLap_clm_comp ℓ hY, hharm, map_smul]

end FlatConservation

/-! ### The Minkowski form of signature `(+, +, -)` -/

/-- `minkowski21` as a continuous bilinear form. -/
noncomputable def minkowski21L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ minkowski21
      (fun a a' b => by simp [minkowski21]; ring) (fun c a b => by simp [minkowski21]; ring)
      (fun a b b' => by simp [minkowski21]; ring)
      (fun c a b => by simp [minkowski21]; ring))).toContinuousLinearMap

@[simp] theorem minkowski21L_apply (a b : Fin 3 → ℝ) : minkowski21L a b = minkowski21 a b := rfl

theorem minkowski21L_symm (a b : Fin 3 → ℝ) : minkowski21L a b = minkowski21L b a := by
  simp [minkowski21]; ring

/-- The Ernst hyperboloid point `(Z_M, Z_J, χ) = (0, 0, ½)` of flat space (`V = 1`, `ω = 0`). -/
theorem minkowski21_flat_point : minkowski21L ![0, 0, 1 / 2] ![0, 0, 1 / 2] = -1 / 4 := by
  simp [minkowski21]; norm_num

end StationaryEnds
