module

public import StationaryEnds.RiemannianAppendix.BoundaryRestriction

/-!
# From periods and the boundary Stokes identity to isotropy

The homology map is the actual winding matrix on all angular
generators. Integral spanning gives surjectivity over the rationals.
The symplectic transpose lands in the kernel by the period identity,
and it exhausts the kernel by dimension.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory


namespace Cut.Periods

variable {P : Type*} [MetricSpace P] {n : ℕ}
variable (H : Periods P n) (T : Fin n → TorusParameter P)

def mer (i k : Fin n) : ℚ := H.cls (T i).meridian k

def lon (i k : Fin n) : ℚ := H.cls (T i).longitude k

/-- The vanishing oriented boundary period of two closed one-forms. -/
def Stokes : Prop :=
  ∀ j k, ∑ i, (H.mer T i j * H.lon T i k - H.lon T i j * H.mer T i k) = 0

def matrix : (Fin n → Slope) →ₗ[ℚ] (Fin n → ℚ) where
  toFun v k := ∑ i, ((v i).1 * H.mer T i k + (v i).2 * H.lon T i k)
  map_add' a b := by
    ext k
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' s a := by
    ext k
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_apply (v : Fin n → Slope) (k : Fin n) :
    H.matrix T v k = ∑ i, ((v i).1 * H.mer T i k + (v i).2 * H.lon T i k) := rfl

theorem matrix_single (i k : Fin n) (w : Slope) :
    H.matrix T (Pi.single i w) k = w.1 * H.mer T i k + w.2 * H.lon T i k := by
  rw [matrix_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

def symp : (Fin n → ℚ) →ₗ[ℚ] (Fin n → Slope) where
  toFun a i := (∑ j, a j * H.lon T i j,-∑ j, a j * H.mer T i j)
  map_add' a b := by
    ext i <;> simp [add_mul,Finset.sum_add_distrib,add_comm]
  map_smul' s a := by
    ext i <;> simp [mul_assoc,Finset.mul_sum]

theorem adjoint (a : Fin n → ℚ) (v : Fin n → Slope) :
    bdryForm (H.symp T a) v = ∑ j, a j * H.matrix T v j := by
  simp only [bdryForm,symp,LinearMap.coe_mk,AddHom.coe_mk,matrix_apply,neg_mul,
    Finset.sum_mul,Finset.mul_sum,sub_neg_eq_add,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem column (h : H.Spans T) (i : Fin n) :
    ∃ v, H.matrix T v = Pi.single i 1 := by
  obtain ⟨r,hr⟩ := h i
  refine ⟨fun j => ((r (j,0):ℚ),(r (j,1):ℚ)),?_⟩
  ext k
  have hh := congrArg (fun t : ℤ => (t:ℚ)) (hr k)
  rw [Fintype.sum_prod_type] at hh
  simpa [matrix_apply,mer,lon,cls,TorusParameter.generators,Fin.sum_univ_two,
    Pi.single_apply,eq_comm] using hh

theorem surjective_matrix (h : H.Spans T) : Function.Surjective (H.matrix T) := by
  choose v hv using H.column T h
  intro a
  refine ⟨∑ i, a i • v i,?_⟩
  ext j
  simp [map_sum,hv,Finset.sum_apply,Pi.single_apply]

theorem injective_symp (h : H.Spans T) : Function.Injective (H.symp T) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  ext i
  obtain ⟨v,hv⟩ := H.column T h i
  simpa [ha,hv,bdryForm,Pi.single_apply] using (H.adjoint T a v).symm

theorem annihilates (h : H.Stokes T) : LinearMap.range (H.symp T) ≤ LinearMap.ker (H.matrix T) := by
  rintro _ ⟨a,rfl⟩
  rw [LinearMap.mem_ker]
  ext k
  simp only [Pi.zero_apply,matrix_apply,symp,LinearMap.coe_mk,AddHom.coe_mk,neg_mul,
    Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [← mul_zero (a j),← h k j,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exact_range (hs : H.Spans T) (h : H.Stokes T) :
    LinearMap.range (H.symp T) = LinearMap.ker (H.matrix T) := by
  apply Submodule.eq_of_le_of_finrank_le (H.annihilates T h)
  have hr := (H.matrix T).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (H.surjective_matrix T hs)] at hr
  rw [LinearMap.finrank_range_of_inj (H.injective_symp T hs)]
  simp [Slope,Module.finrank_pi_fintype,Module.finrank_prod] at hr ⊢
  omega

theorem isotropic (hs : H.Spans T) (h : H.Stokes T) (v : Fin n → Slope)
    (hv : v ∈ LinearMap.ker (H.matrix T)) (w : Fin n → Slope)
    (hw : w ∈ LinearMap.ker (H.matrix T)) : bdryForm v w = 0 := by
  rw [← H.exact_range T hs h] at hv
  obtain ⟨a,rfl⟩ := hv
  rw [adjoint,LinearMap.mem_ker.mp hw]
  simp

/-- The resulting piece uses the given generators, with no change
of the angular bases. -/
def piece (hs : H.Spans T) (h : H.Stokes T) : Piece where
  n := n
  π := H.matrix T
  isotropic := H.isotropic T hs h

end Cut.Periods

end StationaryEnds.RiemannianAppendix
