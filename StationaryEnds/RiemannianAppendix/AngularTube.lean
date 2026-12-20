module

public import StationaryEnds.RiemannianAppendix.SmoothPhase
public import StationaryEnds.RiemannianAppendix.ContinuousIntersection
public import StationaryEnds.RiemannianAppendix.PatchJacobian

/-!
# Oriented angular tubes and the change of variables for three one-forms

Split the Euclidean coordinates into time and two angles. The
orientation fixes the sign in the Stokes integral. The half-open
angular square avoids double-counting at the seam.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Cut.FacePatch

namespace Cut.Stokes

abbrev Covector := E3 →L[ℝ] ℝ

def trilinear (a b c : Covector) : ℝ := triple a b c (axes 0) (axes 1) (axes 2)

def rows (A : Fin 3 → Covector) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => A i (axes j)

theorem rows_comp (A : Fin 3 → Covector) (L : E3 →L[ℝ] E3) :
    rows (fun i => (A i).comp L) = rows A * LinearMap.toMatrix axes axes L.toLinearMap := by
  ext i j
  simp only [rows,Matrix.mul_apply,Matrix.of_apply,ContinuousLinearMap.comp_apply,
    LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
  conv_lhs => rw [← axes.sum_repr (L (axes j))]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem rows_det (a b c : Covector) : (rows ![a,b,c]).det = trilinear a b c := by
  simp [rows,Matrix.det_fin_three,trilinear,triple,skew]
  ring

theorem transform (a b c : Covector) (L : E3 →L[ℝ] E3) :
    trilinear (a.comp L) (b.comp L) (c.comp L) = L.det * trilinear a b c := by
  rw [← rows_det,← rows_det,show ![a.comp L,b.comp L,c.comp L] =
    (fun i => ((![a,b,c] i : Covector).comp L)) from by funext i; fin_cases i <;> rfl,
    rows_comp,Matrix.det_mul,LinearMap.det_toMatrix,mul_comm]

def join (t : ℝ) (z : Plane) := splitL.symm (t,z)

theorem split_join (t : ℝ) (z : Plane) : splitL (join t z) = (t,z) :=
  splitL.apply_symm_apply _

theorem join_split (x : E3) : join (splitL x).1 (splitL x).2 = x :=
  splitL.symm_apply_apply _

theorem join_smooth (t : ℝ) : ContDiff ℝ 2 (join t) :=
  splitL.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem join_deriv (t : ℝ) (z v : Plane) :
    fderiv ℝ (join t) z v = join 0 v := by
  have h := splitL.symm.toContinuousLinearMap.hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z))
  exact congrArg (fun L : Plane →L[ℝ] E3 => L v) h.fderiv

def strip := {x : E3 | |(splitL x).1| < 4}

theorem open_strip : IsOpen strip :=
  isOpen_lt (by fun_prop) continuous_const

theorem join_mem {t : ℝ} (ht : |t| < 4) (z : Plane) : join t z ∈ strip := by
  unfold strip
  simp [split_join,ht]

/-- A smooth oriented two-sided collar in physical Cartesian coordinates.
Time increases toward the exterior of the compact piece. -/
structure Tube where
  φ : E3 → E3
  smooth : ContDiff ℝ 2 φ
  positive : ∀ x ∈ strip, 0 < (fderiv ℝ φ x).det
  fibers : ∀ x ∈ strip, ∀ y ∈ strip, φ x = φ y ↔
    (splitL x).1 = (splitL y).1 ∧ flatTorus.φ (splitL x).2 = flatTorus.φ (splitL y).2

namespace Tube

variable (T : Tube)

def slice (t : ℝ) := T.φ ∘ join t

theorem slice_smooth (t : ℝ) : ContDiff ℝ 2 (T.slice t) :=
  T.smooth.comp (join_smooth _)

theorem slice_eq {t u : ℝ} (ht : |t| < 4) (hu : |u| < 4) {z w : Plane} :
    T.slice t z = T.slice u w ↔ t = u ∧ flatTorus.φ z = flatTorus.φ w := by
  simpa [slice,split_join] using T.fibers _ (join_mem ht z) _ (join_mem hu w)

theorem first {t : ℝ} (ht : |t| < 4) (z : Plane) :
    T.slice t (z + (1,0)) = T.slice t z :=
  (T.slice_eq ht ht).mpr ⟨rfl,flatTorus.first z⟩

theorem second {t : ℝ} (ht : |t| < 4) (z : Plane) :
    T.slice t (z + (0,1)) = T.slice t z :=
  (T.slice_eq ht ht).mpr ⟨rfl,flatTorus.second z⟩

def tile := Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1

def slab := splitL ⁻¹' (Icc (0:ℝ) 1 ×ˢ tile)

def band := T.φ '' slab

theorem slab_measurable : MeasurableSet slab :=
  (measurableSet_Icc.prod (measurableSet_Ico.prod measurableSet_Ico)).preimage splitL.continuous.measurable

theorem time_lt {t : ℝ} (ht : t ∈ Icc 0 1) : |t| < 4 := by
  rw [abs_of_nonneg ht.1]
  exact ht.2.trans_lt (by norm_num)

theorem in_strip : slab ⊆ strip := fun _ h => time_lt h.1

theorem same_tile {z w : Plane} (hz : z ∈ tile) (hw : w ∈ tile)
    (he : flatTorus.φ z = flatTorus.φ w) : z = w := by
  have aux {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1) (h : (s:Circle) = (t:Circle)) :
      s = t := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := (1:ℝ)) _ _).mp h
    · simpa using hs
    · simpa using ht
  exact Prod.ext (aux hz.1 hw.1 (congrArg Prod.fst he)) (aux hz.2 hw.2 (congrArg Prod.snd he))

theorem inj : InjOn T.φ slab := by
  intro x hx y hy he
  obtain ⟨h,hh⟩ := (T.fibers _ (in_strip hx) _ (in_strip hy)).mp he
  exact splitL.injective (Prod.ext h (same_tile hx.2 hy.2 hh))

theorem band_measurable : MeasurableSet T.band :=
  slab_measurable.image_of_continuousOn_injOn T.smooth.continuous.continuousOn T.inj

theorem tile_rep (z : Plane) : ∃ w ∈ tile, flatTorus.φ z = flatTorus.φ w := by
  have h (s : ℝ) : (s:Circle) = ((Int.fract s:ℝ):Circle) := by
    have h₀ : ((⌊s⌋:ℝ):Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨⌊s⌋,by simp⟩
    rw [Int.fract,AddCircle.coe_sub,h₀,sub_zero]
  refine ⟨(Int.fract z.1,Int.fract z.2),
    ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  exact Prod.ext (h _) (h _)

theorem slice_mem {t : ℝ} (ht : t ∈ Icc 0 1) (z : Plane) : T.slice t z ∈ T.band := by
  obtain ⟨w,hw,he⟩ := tile_rep z
  refine ⟨join t w,?_,((T.slice_eq (time_lt ht) (time_lt ht)).mpr ⟨rfl,he⟩).symm⟩
  rw [slab,mem_preimage,split_join]
  exact ⟨ht,hw⟩

theorem decompose {x : E3} (hx : x ∈ T.band) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ z ∈ tile, x = T.slice t z := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,hy.1,_,hy.2,by rw [slice,Function.comp_apply,join_split]⟩

end Tube

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
