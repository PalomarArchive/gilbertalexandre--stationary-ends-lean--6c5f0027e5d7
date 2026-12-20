module

public import StationaryEnds.HarmonicRicciExact

/-!
# Linear target symmetries of the harmonic Einstein–Ernst equations

The target Minkowski form controls the stress tensor. Linear isometries
of this form therefore preserve the system. Reflection of the first
coordinate supplies the other sign of the Schwarzschild mass potential.
-/

@[expose] public section

namespace StationaryEnds.HarmonicRicci

open Filter Topology Matrix
open scoped ContDiff

noncomputable section

local notation "E3" => Fin 3 → ℝ

variable {U : Set E3} {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ} {Y : E3 → E3}
    (L : E3 →L[ℝ] E3)

lemma target_pd {y : E3} (hd : DifferentiableAt ℝ Y y) (i : Fin 3) :
    pd i (L ∘ Y) y = L (pd i Y y) := by
  rw [pd_of_hasFDerivAt (L.hasFDerivAt.comp y hd.hasFDerivAt)]
  rfl

lemma target_second {y : E3} (hd : ContDiffAt ℝ ∞ Y y) (i j : Fin 3) :
    pd i (pd j (L ∘ Y)) y = L (pd i (pd j Y) y) := by
  have he : pd j (L ∘ Y) =ᶠ[𝓝 y] L ∘ pd j Y :=
    ((hd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ h =>
      target_pd L (h.differentiableAt (by simp)) j
  have hs : ContDiffAt ℝ 1 (pd j Y) y :=
    (hd.fderiv_right (by simp)).clm_apply contDiffAt_const
  rw [pd_congr he,target_pd L (hs.differentiableAt (by simp))]

theorem target_laplacian {y : E3} (hd : ContDiffAt ℝ ∞ Y y) :
    covLap g gi (L ∘ Y) y = L (covLap g gi Y y) := by
  simp only [covLap,covLapAt,covHessAt,target_second L hd,target_pd L
    (hd.differentiableAt (by simp)),map_sum,map_sub,map_smul]

theorem LiteralEinsteinErnst.target (h : LiteralEinsteinErnst U g gi Y)
    (hL : ∀ a b, minkowski21L (L a) (L b) = minkowski21L a b) :
    LiteralEinsteinErnst U g gi (L ∘ Y) := by
  have hs (y : E3) (hy : y ∈ U) (i j : Fin 3) :
      stressT minkowski21L (L ∘ Y) i j y = stressT minkowski21L Y i j y := by
    simp only [stressT,target_pd L ((h.contDiffAt_Y hy).differentiableAt (by simp)),hL]
  refine ⟨h.isOpen,h.smooth_g,h.smooth_gi,L.contDiff.comp_contDiffOn h.smooth_Y,
    h.inv,h.symm,h.harmonic,?_,?_,?_⟩
  · exact fun y hy i j => (h.ricci_eq y hy i j).trans (hs y hy i j).symm
  · intro y hy
    rw [target_laplacian L (h.contDiffAt_Y hy),h.ernst y hy,map_smul]
    simp only [Function.comp_apply,curvedTrace,hs y hy]
  · intro y hy
    rw [Function.comp_apply,hL,h.hyperboloid y hy]

/-- Reversal of the mass potential, preserving spin and the third coordinate. -/
def reflectMass : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.pi fun i => if i = 0 then -ContinuousLinearMap.proj i
    else ContinuousLinearMap.proj i

lemma reflection_metric (x y : E3) :
    minkowski21L (reflectMass x) (reflectMass y) = minkowski21L x y := by
  change reflectMass x 0 * reflectMass y 0 + reflectMass x 1 * reflectMass y 1 -
    reflectMass x 2 * reflectMass y 2 = x 0 * y 0 + x 1 * y 1 - x 2 * y 2
  simp [reflectMass]

theorem schwarzschild_reflected {m : ℝ} (hm : 0 < m) :
    LiteralEinsteinErnst (schwU m) (schwG m) (schwGi m) (schwY (-m)) := by
  have hr : schwY (-m) = reflectMass ∘ schwY m := by
    funext x i
    fin_cases i <;> simp [schwY,reflectMass,sP,sX]
    ring
  rw [hr]
  exact (schwarzschild_literal hm).target reflectMass reflection_metric

end

end StationaryEnds.HarmonicRicci
