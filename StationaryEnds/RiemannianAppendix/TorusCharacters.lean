module

public import StationaryEnds.RiemannianAppendix.PuncturedLift
public import StationaryEnds.RiemannianAppendix.LoopArclength

/-!
# Circle characters of an intrinsic torus

An arbitrary continuous map from a torus to the circle is an integer
combination of the two angular coordinates plus a continuous real
phase. We descend the periodic part of the lift over the plane through
the product quotient. In particular, agreement on all windings gives
a correction by a real function, suitable for gluing maps.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric


namespace Cut

variable {Y : Type*} [MetricSpace Y]

theorem winding_add (f g : C(Y,Circle)) (γ : RectLoop Y) :
    winding (f+g) γ = winding f γ + winding g γ := by
  obtain ⟨u,hu⟩ := Lift.exists_lift γ.continuous f.continuous
  obtain ⟨v,hv⟩ := Lift.exists_lift γ.continuous g.continuous
  have hh : Lift γ.path (f+g) (u+v) 0 1 := by
    refine ⟨hu.cont.add hv.cont,fun t ht => ?_⟩
    simp only [Pi.add_apply,AddCircle.coe_add,hu.coe _ ht,hv.coe _ ht]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,winding_eq _ _ hu,winding_eq _ _ hv,winding_eq _ _ hh]
  simp only [Pi.add_apply]
  ring

/-- Evaluation of the additive group of circle maps on a fixed loop. -/
def evaluation (γ : RectLoop Y) : C(Y,Circle) →+ ℤ :=
  AddMonoidHom.mk' (fun f => winding f γ) (fun f g => winding_add f g γ)

theorem winding_sub (f g : C(Y,Circle)) (γ : RectLoop Y) :
    winding (f-g) γ = winding f γ - winding g γ :=
  map_sub (evaluation γ) f g

theorem winding_mul (a : ℤ) (f : C(Y,Circle)) (γ : RectLoop Y) :
    winding (a • f) γ = a * winding f γ :=
  ((evaluation γ).map_zsmul _ _).trans (zsmul_eq_mul _ _)

def phase (u : C(Y,ℝ)) : C(Y,Circle) :=
  ⟨_,(AddCircle.continuous_mk' (1:ℝ)).comp u.continuous⟩

theorem winding_phase (u : C(Y,ℝ)) (γ : RectLoop Y) : winding (phase u) γ = 0 := by
  have h : Lift γ.path (phase u) (u ∘ γ.path) 0 1 :=
    ⟨u.continuous.comp_continuousOn γ.continuous,fun _ _ => rfl⟩
  apply Int.cast_injective (α := ℝ)
  rw [winding_eq _ _ h]
  simp [γ.closed]

theorem winding_post {Z : Type*} [MetricSpace Z] (γ : RectLoop Y)
    {b : Y → Z} {s : Set Y} {K : NNReal} (hb : LipschitzOnWith K b s)
    (hs : γ.trace ⊆ s) (f : C(Z,Circle)) (g : C(Y,Circle))
    (he : ∀ t ∈ Icc (0:ℝ) 1, f (b (γ.path t)) = g (γ.path t)) :
    winding f (γ.post hb hs) = winding g γ := by
  obtain ⟨u,hu⟩ := Lift.exists_lift γ.continuous g.continuous
  have h : Lift (γ.post hb hs).path f u 0 1 :=
    ⟨hu.cont,fun t ht => (hu.coe t ht).trans (he t ht).symm⟩
  apply Int.cast_injective (α := ℝ)
  rw [winding_eq _ _ hu,winding_eq _ _ h]

namespace Character

def p : C(Plane,Circle × Circle) :=
  ⟨fun z => ((z.1 : Circle),(z.2 : Circle)),
    (AddCircle.continuous_mk' (1:ℝ)).prodMap (AddCircle.continuous_mk' (1:ℝ))⟩

theorem quotient : IsQuotientMap p := by
  have ho := (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap
  have hs : Function.Surjective (fun x : ℝ => (x : Circle)) := QuotientAddGroup.mk_surjective
  exact (ho.prodMap ho).isQuotientMap p.continuous (hs.prodMap hs)

theorem period (v : Plane) (hv : p v = 0)
    {f : C(Circle × Circle,Circle)} {u : C(Plane,ℝ)} (hu : ∀ z, (u z : Circle) = f (p z)) :
    ∃ a : ℤ, ∀ z, u (z+v) = u z + a := by
  have h : ∀ z, p (z+v) = p z := by
    intro z
    have he : p (z+v) = p z + p v :=
      Prod.ext (AddCircle.coe_add _ _ _) (AddCircle.coe_add _ _ _)
    rw [he,hv,add_zero]
  have hh : (fun z => u (z+v) - u z) = fun _ => u v - u 0 := by
    refine (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq (by fun_prop) continuous_const ?_
      0 (by simp)
    ext z
    change ((u (z+v) - u z : ℝ) : Circle) = ((u v - u 0 : ℝ) : Circle)
    rw [AddCircle.coe_sub,AddCircle.coe_sub,hu,hu,hu,hu,h,hv]
    rw [show p 0 = 0 from Prod.ext (AddCircle.coe_zero _) (AddCircle.coe_zero _)]
    simp
  have h₀ : ((u v - u 0 : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_sub,hu,hu,hv]
    rw [show p 0 = 0 from Prod.ext (AddCircle.coe_zero _) (AddCircle.coe_zero _)]
    simp
  obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_iff _).mp h₀
  rw [zsmul_eq_mul,mul_one] at ha
  refine ⟨a,fun z => ?_⟩
  have he : u (z+v) - u z = u v - u 0 := congrFun hh z
  linarith

theorem coe_diff {x y : ℝ} (h : (x : Circle) = (y : Circle)) :
    ∃ a : ℤ, x = y + a := by
  obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_iff _).mp
    (show ((x-y:ℝ) : Circle) = 0 by rw [AddCircle.coe_sub,h,sub_self])
  rw [zsmul_eq_mul,mul_one] at ha
  exact ⟨a,by linarith⟩

theorem descend {u : C(Plane,ℝ)} (h₁ : Function.Periodic u (1,0))
    (h₂ : Function.Periodic u (0,1)) : ∃ v : C(Circle × Circle,ℝ), ∀ z, v (p z) = u z := by
  have h : Function.FactorsThrough u p := by
    intro x y hxy
    obtain ⟨a,ha⟩ := coe_diff (x := x.1) (y := y.1) (congrArg Prod.fst hxy)
    obtain ⟨b,hb⟩ := coe_diff (x := x.2) (y := y.2) (congrArg Prod.snd hxy)
    have he : x = y + a • ((1,0):Plane) + b • ((0,1):Plane) := by
      ext <;> simp [ha,hb,zsmul_eq_mul]
    rw [he,h₂.zsmul b,h₁.zsmul a]
  refine ⟨quotient.lift u h,fun z => ?_⟩
  exact DFunLike.congr_fun (quotient.lift_comp u h) z

theorem split (f : C(Circle × Circle,Circle)) :
    ∃ (a b : ℤ) (v : C(Circle × Circle,ℝ)),
      ∀ x, f x = a • x.1 + b • x.2 + (v x : Circle) := by
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (f (p 0))
  obtain ⟨u,⟨_,hu⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    (f.comp p) (0:Plane) t ht
  have he : ∀ z, (u z : Circle) = f (p z) := congrFun hu
  obtain ⟨a,ha⟩ := period (1,0)
    (Prod.ext (AddCircle.coe_period _) (AddCircle.coe_zero _)) he
  obtain ⟨b,hb⟩ := period (0,1)
    (Prod.ext (AddCircle.coe_zero _) (AddCircle.coe_period _)) he
  let g : C(Plane,ℝ) := ⟨fun z => u z - ((a:ℝ)*z.1 + (b:ℝ)*z.2),by fun_prop⟩
  have h₁ : Function.Periodic g (1,0) := by
    intro z
    change u (z+(1,0)) - ((a:ℝ)*(z.1+1) + (b:ℝ)*(z.2+0)) =
      u z - ((a:ℝ)*z.1 + (b:ℝ)*z.2)
    rw [ha]
    ring
  have h₂ : Function.Periodic g (0,1) := by
    intro z
    change u (z+(0,1)) - ((a:ℝ)*(z.1+0) + (b:ℝ)*(z.2+1)) =
      u z - ((a:ℝ)*z.1 + (b:ℝ)*z.2)
    rw [hb]
    ring
  obtain ⟨v,hv⟩ := descend h₁ h₂
  refine ⟨a,b,v,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := quotient.surjective x
  rw [← he,hv]
  change (u z : Circle) = a • (z.1 : Circle) + b • (z.2 : Circle) +
    ((u z - ((a:ℝ)*z.1 + (b:ℝ)*z.2) : ℝ) : Circle)
  rw [← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,zsmul_eq_mul,zsmul_eq_mul,
    ← AddCircle.coe_add,← AddCircle.coe_add,add_sub_cancel]


end Character
namespace Torus

variable {A : Torus}

def first (e : A.T ≃ₜ Circle × Circle) : C(A.T,Circle) := ⟨_,e.continuous.fst⟩

def second (e : A.T ≃ₜ Circle × Circle) : C(A.T,Circle) := ⟨_,e.continuous.snd⟩

/-- Intrinsic coordinates compatible with the chosen intersection
basis, with rectifiable representative coordinate circles. -/
structure Frame (A : Torus) where
  e : A.T ≃ₜ Circle × Circle
  cls : ∀ γ, A.cls γ = ((winding (first (A := A) e) γ : ℚ),(winding (second (A := A) e) γ : ℚ))
  horizontal : BoundedVariationOn (fun t : ℝ => e.symm ((t : Circle),0)) (Icc 0 1)
  vertical : BoundedVariationOn (fun t : ℝ => e.symm (0,(t : Circle))) (Icc 0 1)

namespace Frame

variable (E : Frame A)

def u := first (A := A) E.e

def v := second (A := A) E.e

def cross (a b : ℤ) : Slope →ₗ[ℚ] ℚ :=
  (a:ℚ) • LinearMap.fst ℚ ℚ ℚ + (b:ℚ) • LinearMap.snd ℚ ℚ ℚ

include E in
theorem split (f : C(A.T,Circle)) : ∃ (a b : ℤ) (h : C(A.T,ℝ)),
    f = a • E.u + b • E.v + phase h := by
  obtain ⟨a,b,h,he⟩ := Character.split (f.comp ⟨_,E.e.symm.continuous⟩)
  refine ⟨a,b,h.comp ⟨_,E.e.continuous⟩,?_⟩
  ext x
  have hh : f (E.e.symm (E.e x)) =
      a • (E.e x).1 + b • (E.e x).2 + (h (E.e x) : Circle) := he (E.e x)
  rw [E.e.symm_apply_apply] at hh
  exact hh

theorem formula (a b : ℤ) (h : C(A.T,ℝ)) (γ : RectLoop A.T) :
    (winding (a • E.u + b • E.v + phase h) γ : ℚ) = cross a b (A.cls γ) := by
  rw [winding_add,winding_phase,winding_add,winding_mul,winding_mul,add_zero,E.cls]
  push_cast
  rfl

include E in
theorem character (f : C(A.T,Circle)) :
    ∃ m : Slope →ₗ[ℚ] ℚ, ∀ γ, (winding f γ : ℚ) = m (A.cls γ) := by
  obtain ⟨a,b,h,rfl⟩ := E.split f
  exact ⟨cross a b,E.formula a b h⟩

def α : RectLoop A.T where
  path t := E.e.symm ((t : Circle),0)
  continuous := (E.e.symm.continuous.comp
    ((AddCircle.continuous_mk' (1:ℝ)).prodMk continuous_const)).continuousOn
  closed := by rw [AddCircle.coe_zero,AddCircle.coe_period]
  finite := E.horizontal

def β : RectLoop A.T where
  path t := E.e.symm (0,(t : Circle))
  continuous := (E.e.symm.continuous.comp
    (continuous_const.prodMk (AddCircle.continuous_mk' (1:ℝ)))).continuousOn
  closed := by rw [AddCircle.coe_zero,AddCircle.coe_period]
  finite := E.vertical

theorem cls_α : A.cls E.α = (1,0) := by
  have hu : Lift E.α.path E.u id 0 1 := by
    refine ⟨continuousOn_id,fun t _ => ?_⟩
    change (t : Circle) = (E.e (E.e.symm ((t:Circle),0))).1
    rw [E.e.apply_symm_apply]
  have hv : Lift E.α.path E.v (fun _ => 0) 0 1 := by
    refine ⟨continuousOn_const,fun t _ => ?_⟩
    change ((0:ℝ) : Circle) = (E.e (E.e.symm ((t:Circle),0))).2
    rw [E.e.apply_symm_apply,AddCircle.coe_zero]
  have h₁ : winding E.u E.α = 1 := by
    apply Int.cast_injective (α := ℝ)
    rw [winding_eq _ _ hu]
    simp
  have h₂ : winding E.v E.α = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [winding_eq _ _ hv]
    simp
  rw [E.cls]
  change ((winding E.u E.α : ℚ),(winding E.v E.α : ℚ)) = _
  simp [h₁,h₂]

theorem cls_β : A.cls E.β = (0,1) := by
  have hu : Lift E.β.path E.u (fun _ => 0) 0 1 := by
    refine ⟨continuousOn_const,fun t _ => ?_⟩
    change ((0:ℝ) : Circle) = (E.e (E.e.symm (0,(t:Circle)))).1
    rw [E.e.apply_symm_apply,AddCircle.coe_zero]
  have hv : Lift E.β.path E.v id 0 1 := by
    refine ⟨continuousOn_id,fun t _ => ?_⟩
    change (t : Circle) = (E.e (E.e.symm (0,(t:Circle)))).2
    rw [E.e.apply_symm_apply]
  have h₁ : winding E.u E.β = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [winding_eq _ _ hu]
    simp
  have h₂ : winding E.v E.β = 1 := by
    apply Int.cast_injective (α := ℝ)
    rw [winding_eq _ _ hv]
    simp
  rw [E.cls]
  change ((winding E.u E.β : ℚ),(winding E.v E.β : ℚ)) = _
  simp [h₁,h₂]

include E in
theorem lift (f : C(A.T,Circle)) (h : ∀ γ, winding f γ = 0) :
    ∃ g : C(A.T,ℝ), f = phase g := by
  obtain ⟨a,b,g,rfl⟩ := E.split f
  have h₁ := E.formula a b g E.α
  have h₂ := E.formula a b g E.β
  rw [h,E.cls_α] at h₁
  rw [h,E.cls_β] at h₂
  have ha : a = 0 := by simpa [cross] using h₁.symm
  have hb : b = 0 := by simpa [cross] using h₂.symm
  exact ⟨g,by simp [ha,hb]⟩

include E in
theorem detect (γ : RectLoop A.T) (h : A.cls γ ≠ 0) :
    ∃ f : C(A.T,Circle), winding f γ ≠ 0 := by
  by_contra! hn
  exact h (by rw [E.cls,hn,hn]; simp)

end Frame
end Torus

end Cut

end StationaryEnds.RiemannianAppendix
