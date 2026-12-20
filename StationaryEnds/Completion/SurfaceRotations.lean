module

public import StationaryEnds.Completion.SurfaceImmersion

/-!
# Rotation equivariance and trivial rotational holonomy

Rotating the initial flag rotates the parameters of its development.
Any nontrivial rotational part of a deck transformation would have
a fixed point and would fix an orthonormal pair there. Consequently
equal base points lift to identical flags.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Lift

open MetricConnection

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f u : E3 → ℝ} {p : Flag} {A : ChristoffelField}

def rotate (c s : ℝ) (z : Chart) : Chart :=
  (c*z.1 - s*z.2,s*z.1 + c*z.2)

def twist (c s : ℝ) (p : Flag) : Flag := (p.1,turn p.2 c s)

def velocity (A : ChristoffelField) (u : E3 → ℝ) (z : Chart) (p : Flag) :=
  columns (first A u p) (second A u p) z

theorem twist_mem (hp : p ∈ flags S g f) {c s : ℝ} (hr : c^2 + s^2 = 1) :
    twist c s p ∈ flags S g f := by
  have h := hp.2
  refine ⟨hp.1,⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [twist,turn,map_add,map_smul,add_apply,smul_apply,h.aa,h.ba,h.ab,h.bb,
      smul_eq_mul,h.left,h.right] <;> nlinarith

theorem twist_carry (c s : ℝ) (p : Flag) (A : ChristoffelField) (v : E3) (w : ℝ) :
    twist c s (carry A p v w) = carry A (twist c s p) v w := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [twist,turn,carry,map_add,map_smul] <;> module

theorem twist_velocity (c s : ℝ) (z : Chart) (p : Flag) (A : ChristoffelField) (u : E3 → ℝ) :
    velocity A u z (twist c s p) = twist c s (velocity A u (rotate c s z) p) := by
  rw [velocity,velocity,first,first,second,second,carry_columns,carry_columns,twist_carry]
  congr 1
  · simp only [X,Y,twist,turn,rotate,columns_apply]
    module
  · simp only [ω₁,ω₂,X,Y,twist,turn,rotate,map_smul,map_add,smul_eq_mul]
    ring

theorem twist_deriv (c s : ℝ) {y : ℝ → Flag} {t : ℝ} {q : Flag}
    (hd : HasDerivAt y q t) :
    HasDerivAt (fun r => twist c s (y r)) (twist c s q) t := by
  obtain ⟨hx,ha,hb⟩ := components hd
  exact hx.prodMk (((ha.const_smul c).add (hb.const_smul s)).prodMk
    ((ha.const_smul (-s)).add (hb.const_smul c)))

theorem velocity_lipschitz (H : FlatPotential C f S u) (z : Chart) :
    ∃ K, LipschitzOnWith K (velocity (adjustmentL C f) u z) (flags S g f) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact H.compact_flags
  intro q hq
  have h₁ : ContDiffAt ℝ 1 (fun _ : Flag => z.1) q := contDiffAt_const
  have h₂ : ContDiffAt ℝ 1 (fun _ : Flag => z.2) q := contDiffAt_const
  have h : ContDiffAt ℝ 1 (velocity (adjustmentL C f) u z) q :=
    (h₁.smul ((fields H).1.smooth _ hq)).add
      (h₂.smul ((fields H).2.smooth _ hq))
  obtain ⟨K,U,hU,hk⟩ := h.exists_lipschitzOnWith
  exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hk⟩

namespace Development

variable (D : Development C f u S) (H : FlatPotential C f S u) (hp : p ∈ flags S g f)

include hp in
theorem line (z : Chart) (t : ℝ) :
    HasDerivAt (fun r : ℝ => D.run p (r • z))
      (velocity (adjustmentL C f) u z (D.run p (t • z))) t := by
  have h : HasDerivAt (fun r : ℝ => r • z) z t := by
    simpa using (hasDerivAt_id' t).smul_const z
  exact (D.solve _ hp _).comp_hasDerivAt t h

include H hp

theorem equivariant {c s : ℝ} (hr : c^2+s^2 = 1) (z : Chart) :
    D.run (twist c s p) z = twist c s (D.run p (rotate c s z)) := by
  let a := fun t : ℝ => D.run (twist c s p) (t • z)
  let b := fun t : ℝ => twist c s (D.run p (t • rotate c s z))
  have h₀ : a 0 = b 0 := by
    simp [a,b,D.zero p hp,D.zero _ (twist_mem hp hr)]
  obtain ⟨K,hK⟩ := velocity_lipschitz H z
  have he : a = b := by
    refine ODE_solution_unique_univ (s := fun _ => flags S g f)
      (v := fun _ => velocity (adjustmentL C f) u z) (fun _ => hK)
      (fun t => ⟨D.line (twist_mem hp hr) z t,D.stays _ (twist_mem hp hr) _⟩)
      (fun t => ⟨?_,twist_mem (D.stays _ hp _) hr⟩) h₀
    rw [show b t = twist c s (D.run p (t • rotate c s z)) from rfl,twist_velocity]
    exact twist_deriv c s (D.line hp (rotate c s z) t)
  simpa only [a,b,one_smul] using congrFun he 1

theorem positive (ho : 0 < orientation f p) (z : Chart) :
    0 < orientation f (D.run p z) :=
  H.orientation_along (D.smooth _ hp).continuous (D.stays _ hp)
    (z := 0) (by rwa [D.zero _ hp]) z

end Development

theorem twist_at (C : MetricConnection g) {q : Flag} (hp : p ∈ flags S g f)
    (hq : q ∈ flags S g f) (he : p.1 = q.1) (hn : ‖Surface.normal f p.1‖ = 1)
    (ho : 0 < orientation f p) (ho' : 0 < orientation f q) :
    ∃ c s : ℝ, c^2+s^2 = 1 ∧ q = twist c s p := by
  rcases p with ⟨x,e⟩
  rcases q with ⟨y,d⟩
  obtain rfl : x = y := he
  obtain ⟨c,s,hr,h⟩ := TangentPair.turn_of_sign C hp.2 hq.2 hn ho ho'
  exact ⟨c,s,hr,Prod.ext rfl h⟩

theorem fixed_twist (hp : p ∈ flags S g f) {c s : ℝ} (h : p = twist c s p) :
    c = 1 ∧ s = 0 := by
  have he : p.2.1 = c • p.2.1 + s • p.2.2 :=
    congrArg (fun q : Flag => q.2.1) h
  have h₁ := congrArg (g p.1 p.2.1) he
  have h₂ := congrArg (g p.1 p.2.2) he
  simp only [map_add,map_smul,smul_eq_mul,hp.2.aa,hp.2.ab,hp.2.ba,hp.2.bb,
    mul_one,mul_zero,zero_add,add_zero] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩

theorem rotation_fixed {c s : ℝ} (h : ¬ (c = 1 ∧ s = 0)) (z w : Chart) :
    ∃ v, z + rotate c s v = w + v := by
  have hd : (1-c)^2 + s^2 ≠ 0 := fun he =>
    h ⟨(sub_eq_zero.mp (squares.mp he).1).symm,(squares.mp he).2⟩
  refine ⟨(((1-c)*(z.1-w.1)-s*(z.2-w.2))/((1-c)^2+s^2),
    (s*(z.1-w.1)+(1-c)*(z.2-w.2))/((1-c)^2+s^2)),?_⟩
  apply Prod.ext <;> simp only [rotate,Prod.fst_add,Prod.snd_add] <;> field_simp <;> ring

namespace Development

variable (D : Development C f u S) (H : FlatPotential C f S u)
  (hp : p ∈ flags S g f) (ho : 0 < orientation f p)

include H hp ho in
theorem frame_eq {z w : Chart} (he : D.chart p z = D.chart p w) :
    D.run p z = D.run p w := by
  obtain ⟨c,s,hr,ht⟩ := twist_at C (D.stays _ hp z) (D.stays _ hp w) he
    (H.unit (D.chart_mem hp z)) (D.positive H hp ho z) (D.positive H hp ho w)
  have h : c = 1 ∧ s = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := rotation_fixed hn z w
    have hh := D.equivariant H (D.stays _ hp z) hr v
    rw [← ht,D.add _ hp,D.add _ hp,hv] at hh
    exact hn (fixed_twist (D.stays _ hp _) hh)
  obtain ⟨rfl,rfl⟩ := h
  simpa [twist,turn] using ht.symm

end Development

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
