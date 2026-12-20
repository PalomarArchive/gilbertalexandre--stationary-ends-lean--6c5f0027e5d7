module

public import StationaryEnds.RiemannianAppendix.PrimitiveInterpolation

/-!
# A global change of angular coordinates

Glue the translated strips. The overlap identity holds on open
intervals at the seams, so the glued map has two derivatives at
integer parameters as well. Its two lattice columns form the
prescribed integral basis.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Primitive

theorem repeat_translation {E H : Type*} [AddCommGroup E] [AddCommGroup H]
    {f : E → H} {a : E} {b : H} (h : ∀ x, f (x+a) = f x + b) (x : E) (n : ℤ) :
    f (x + n • a) = f x + n • b := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_smul,one_smul,← add_assoc,h,ih,add_smul,one_smul,add_assoc]
  | pred i ih =>
    apply add_right_cancel (b := b)
    rw [← h,sub_smul,one_smul,add_assoc,sub_add_cancel,ih,
      sub_smul,one_smul,add_assoc,sub_add_cancel]

variable {F : Plane → ℝ} {B : Frame F}

theorem Frame.advance_int (B : Frame F) (x : Plane) (k : ℤ) :
    F (x + k • B.e) = F x + k := by
  simpa using repeat_translation B.advance x k

namespace Cylinder

variable (A : Cylinder F B)

def glue (z : Plane) : Plane :=
  A.adjusted (z.1-⌊z.1⌋,z.2) + ⌊z.1⌋ • B.e

theorem glue_first (z : Plane) : A.glue (z + (1,0)) = A.glue z + B.e := by
  simp only [glue,Prod.fst_add,Prod.snd_add,add_zero,Int.floor_add_one,Int.cast_add,Int.cast_one,
    add_sub_add_right_eq_sub,add_smul,one_smul,add_assoc]

theorem glue_second (z : Plane) : A.glue (z + (0,1)) = A.glue z + B.k := by
  simp only [glue,Prod.fst_add,Prod.snd_add,add_zero,A.adjusted_vertical,add_right_comm]

theorem glue_phase (z : Plane) : F (A.glue z) = z.1 := by
  rw [glue,B.advance_int,A.adjusted_phase,sub_add_cancel]

theorem glue_local (z : Plane) :
    A.glue =ᶠ[𝓝 z] fun p => A.adjusted (p + (-(⌊z.1⌋:ℝ),0)) + ⌊z.1⌋ • B.e := by
  let k := ⌊z.1⌋
  have hl : (k:ℝ) - 1/3 < z.1 := (sub_lt_self _ (by norm_num)).trans_le (Int.floor_le z.1)
  have hr : z.1 < k + 1 := Int.lt_floor_add_one _
  filter_upwards [continuous_fst.continuousAt (Ioo_mem_nhds hl hr)] with p hp
  have he : p + (-(k:ℝ),0) = (p.1-k,p.2) := by ext <;> simp [sub_eq_add_neg]
  change A.glue p = A.adjusted (p + (-(k:ℝ),0)) + k • B.e
  rw [he,glue]
  rcases le_or_gt (k:ℝ) p.1 with h|h
  · rw [Int.floor_eq_iff.mpr ⟨h,hp.2⟩]
  have hs : p.1-k ∈ Ioo (-(1/3:ℝ)) (1/3) :=
    ⟨by linarith [show (k:ℝ)-1/3 < p.1 from hp.1],by linarith⟩
  have hf : ⌊p.1⌋ = k-1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hs.1]
  rw [hf,Int.cast_sub,Int.cast_one,sub_sub_eq_add_sub,add_sub_right_comm,
    A.adjusted_horizontal hs,sub_smul,one_smul]
  abel


theorem glue_smooth : ContDiff ℝ 2 A.glue := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (((A.adjusted_smooth.comp (contDiff_id.add contDiff_const)).add
    contDiff_const).contDiffAt).congr_of_eventuallyEq (A.glue_local z)

theorem glue_regular (z : Plane) : Function.Injective (fderiv ℝ A.glue z) := by
  rw [(A.glue_local z).fderiv_eq,fderiv_add_const,fderiv_comp_add_right]
  exact A.adjusted_regular _

theorem glue_injective : Function.Injective A.glue := by
  intro x y he
  have h : x.1 = y.1 := (A.glue_phase x).symm.trans ((congrArg F he).trans (A.glue_phase y))
  rw [glue,glue,h] at he
  have hz := A.adjusted_bijective.1 (add_right_cancel he)
  exact Prod.ext h (Prod.mk.inj hz).2

theorem glue_surjective : Function.Surjective A.glue := by
  intro x
  let k := ⌊F x⌋
  obtain ⟨z,hz⟩ := A.adjusted_bijective.2 (x + (-k) • B.e)
  have he : z.1 = F x + (-k:ℤ) := (A.adjusted_phase z).symm.trans
    ((congrArg F hz).trans (B.advance_int x _))
  refine ⟨(F x,z.2),?_⟩
  have hs : (F x - (k:ℝ),z.2) = z := Prod.ext (by rw [he,Int.cast_neg,sub_eq_add_neg]) rfl
  change A.adjusted (F x - (k:ℝ),z.2) + k • B.e = _
  rw [hs,hz,neg_smul,add_assoc,neg_add_cancel,add_zero]


theorem glue_shift (z : Plane) (i j : ℤ) :
    A.glue (z + ((i:ℝ),(j:ℝ))) = A.glue z + i • B.e + j • B.k := by
  have hh : ((i:ℝ),(j:ℝ)) = i • ((1,0):Plane) + j • ((0,1):Plane) := by
    ext <;> simp [zsmul_eq_mul]
  rw [hh,← add_assoc,repeat_translation A.glue_second,repeat_translation A.glue_first]

theorem glue_fibers (z w : Plane) :
    flatTorus.φ (A.glue z) = flatTorus.φ (A.glue w) ↔ flatTorus.φ z = flatTorus.φ w := by
  constructor
  · intro he
    obtain ⟨i,j,hh⟩ := B.span _ _ he
    rw [A.glue_injective (hh.trans (A.glue_shift z i j).symm),flatTorus.integer_shift]
  intro he
  obtain ⟨i,j,rfl⟩ := flatTorus.fibers _ _ he
  have h₁ : Function.Periodic flatTorus.φ B.e := B.first
  have h₂ : Function.Periodic flatTorus.φ B.k := B.second
  rw [A.glue_shift,h₂.zsmul,h₁.zsmul]

end Cylinder
end Cut.Primitive

end StationaryEnds.RiemannianAppendix
