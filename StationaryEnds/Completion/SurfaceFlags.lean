module

public import StationaryEnds.Completion.SurfaceFlatPotential
public import StationaryEnds.RiemannianAppendix.MetricTrace
public import StationaryEnds.RiemannianAppendix.SurfacePolar

/-!
# The compact bundle of tangent orthonormal pairs

The Euclidean alternating form fixes the sign. Two pairs of positive
sign over the same point differ by a unique rotation, and a continuous
family over a connected parameter space cannot change sign.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open MetricConnection

abbrev Flag := E3 × Basis2

structure TangentPair (g : E3 → Bil3) (f : E3 → ℝ) (x : E3) (q : Basis2) : Prop
    extends Ortho (g x) q where
  left : fderiv ℝ f x q.1 = 0
  right : fderiv ℝ f x q.2 = 0

def flags (S : Set E3) (g : E3 → Bil3) (f : E3 → ℝ) :=
  {p : Flag | p.1 ∈ S ∧ TangentPair g f p.1 p.2}

def orientation (f : E3 → ℝ) (p : Flag) := triple (Surface.normal f p.1) p.2.1 p.2.2

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f u : E3 → ℝ} {x a : E3} {q q' : Basis2}

theorem TangentPair.determinant (h : TangentPair g f x q) : determinant2 (g x) q.1 q.2 = 1 := by
  rw [determinant2,h.aa,h.bb,h.ab]
  norm_num

theorem TangentPair.swap (h : TangentPair g f x q) : TangentPair g f x q.swap :=
  ⟨⟨h.bb,h.ba,h.ab,h.aa⟩,h.right,h.left⟩

theorem TangentPair.sign (h : TangentPair g f x q) (C : MetricConnection g)
    (hn : ‖Surface.normal f x‖ = 1) : orientation f (x,q) ≠ 0 := by
  let p := reference (Surface.normal f) (seed (Surface.normal f x)) x
  have hp : Reference (Surface.normal f x) p := reference_basis hn (seed_ne _ _)
  have ha := hp.expand (z := q.1) (by rw [normal_dot,h.left,mul_zero])
  have hb := hp.expand (z := q.2) (by rw [normal_dot,h.right,mul_zero])
  have he := h.determinant
  change triple (Surface.normal f x) q.1 q.2 ≠ 0
  conv_lhs => arg 2; rw [ha]
  conv_lhs => arg 3; rw [hb]
  rw [triple_change,hp.oriented,mul_one]
  intro hd
  conv_lhs at he => arg 2; rw [ha]
  conv_lhs at he => arg 3; rw [hb]
  rw [determinant_change _ _ (C.symm x _ _),hd,show (0:ℝ)^2 = 0 by norm_num,zero_mul] at he
  exact zero_ne_one he

theorem TangentPair.expansion (h : TangentPair g f x q) (C : MetricConnection g)
    (hn : ‖Surface.normal f x‖ = 1) (z : E3) (hz : fderiv ℝ f x z = 0) :
    ∃ a b : ℝ, z = a • q.1 + b • q.2 :=
  tangent_expansion hn (by rw [normal_dot,h.left,mul_zero]) (by rw [normal_dot,h.right,mul_zero])
    (by rw [normal_dot,hz,mul_zero]) (h.sign C hn)

theorem MetricLevel.axes (M : MetricLevel C f S) (hx : x ∈ S) :
    ∃ q, TangentPair g f x q ∧ 0 < orientation f (x,q) := by
  let q := tangentBasis C f x
  have h : TangentPair g f x q :=
    ⟨basis_ortho C f x,C.axis_tangent _ _ (by decide : (0:Fin 3) ≠ 2),
      C.axis_tangent _ _ (by decide : (1:Fin 3) ≠ 2)⟩
  rcases (h.sign C (M.unit hx)).lt_or_gt with hn|hp
  · refine ⟨q.swap,h.swap,?_⟩
    change 0 < triple (Surface.normal f x) q.2 q.1
    rw [triple_swap]
    exact neg_pos.mpr hn
  exact ⟨q,h,hp⟩

theorem MetricLevel.closed_flags (M : MetricLevel C f S) : IsClosed (flags S g f) := by
  apply isClosed_of_closure_subset
  intro p hp
  have hs : p.1 ∈ S := M.compact.isClosed.closure_subset_iff.mpr
    (show Prod.fst '' flags S g f ⊆ S from by rintro _ ⟨x,hx,rfl⟩; exact hx.1)
      (mem_closure_image continuousAt_fst hp)
  have he (u : Flag → ℝ) (a : ℝ) (hu : ContinuousAt u p)
      (hh : ∀ z ∈ flags S g f, u z = a) : u p = a :=
    (isClosed_singleton.closure_subset_iff.mpr
      (show u '' flags S g f ⊆ {a} from by rintro _ ⟨x,hx,rfl⟩; exact hh x hx))
        (mem_closure_image hu hp)
  have hg : ContinuousAt (fun z : Flag => g z.1) p :=
    C.smooth.continuous.continuousAt.comp continuousAt_fst
  have hf : ContinuousAt (fun z : Flag => fderiv ℝ f z.1) p :=
    ((M.smoothLevel _ hs).continuousAt_fderiv (by simp)).comp continuousAt_fst
  have ha : ContinuousAt (fun z : Flag => z.2.1) p := continuousAt_snd.fst
  have hb : ContinuousAt (fun z : Flag => z.2.2) p := continuousAt_snd.snd
  exact ⟨hs,⟨⟨he _ _ ((hg.clm_apply ha).clm_apply ha) (fun _ h => h.2.aa),
    he _ _ ((hg.clm_apply ha).clm_apply hb) (fun _ h => h.2.ab),
    he _ _ ((hg.clm_apply hb).clm_apply ha) (fun _ h => h.2.ba),
    he _ _ ((hg.clm_apply hb).clm_apply hb) (fun _ h => h.2.bb)⟩,
    he _ _ (hf.clm_apply ha) (fun _ h => h.2.left),he _ _ (hf.clm_apply hb) (fun _ h => h.2.right)⟩⟩

theorem MetricLevel.compact_flags (M : MetricLevel C f S) : IsCompact (flags S g f) := by
  obtain ⟨b,hb,h⟩ := metric_lower C M.compact M.connected.nonempty
  apply (M.compact.prod (isCompact_closedBall (0:Basis2) (Real.sqrt (1/b)))).of_isClosed_subset
    M.closed_flags
  intro p hp
  have bound (v : E3) (hv : g p.1 v v = 1) : ‖v‖ ≤ Real.sqrt (1/b) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀' hb).mpr ((h _ hp.1 v).trans_eq hv))
  refine ⟨hp.1,?_⟩
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (bound _ hp.2.aa) (bound _ hp.2.bb)

theorem TangentPair.turn_of_sign (C : MetricConnection g) (h : TangentPair g f x q)
    (k : TangentPair g f x q') (hn : ‖Surface.normal f x‖ = 1)
    (hp : 0 < orientation f (x,q)) (hp' : 0 < orientation f (x,q')) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ q' = turn q a b := by
  obtain ⟨a,b,he⟩ := h.expansion C hn _ k.left
  obtain ⟨c,d,hf⟩ := h.expansion C hn _ k.right
  have hi : a^2+b^2 = 1 := by
    have hz := k.aa
    rw [he] at hz
    simpa [h.aa,h.ab,h.ba,h.bb,sq] using hz
  have hj : a*c+b*d = 0 := by
    have hz := k.ab
    rw [he,hf] at hz
    simp only [map_add,map_smul,add_apply,smul_apply,h.aa,h.ab,h.ba,h.bb,smul_eq_mul] at hz
    linarith
  have ht : a*d-b*c = 1 := by
    have hz := k.determinant
    rw [he,hf,determinant_change _ _ (C.symm x _ _),h.determinant,mul_one] at hz
    change 0 < triple (Surface.normal f x) q'.1 q'.2 at hp'
    rw [he,hf,triple_change] at hp'
    have hb := pos_of_mul_pos_left hp' hp.le
    nlinarith
  have hc : c = -b := by linear_combination -c*hi + a*hj - b*ht
  have hd : d = a := by linear_combination -d*hi + b*hj + a*ht
  exact ⟨a,b,hi,Prod.ext he (by rw [hf,hc,hd]; rfl)⟩

theorem MetricLevel.orientation_cont (M : MetricLevel C f S) {p : Flag} (hp : p.1 ∈ S) :
    ContinuousAt (orientation f) p :=
  ((volumeForm.continuous.continuousAt.comp
    ((M.smooth hp).continuousAt.comp continuousAt_fst)).clm_apply continuousAt_snd.fst).clm_apply
      continuousAt_snd.snd

theorem MetricLevel.orientation_along (M : MetricLevel C f S) {Z : Type}
    [TopologicalSpace Z] [PreconnectedSpace Z] {F : Z → Flag} (hf : Continuous F)
    (hm : ∀ z, F z ∈ flags S g f) {z : Z} (hz : 0 < orientation f (F z)) (w : Z) :
    0 < orientation f (F w) := by
  have hc : Continuous (fun y => orientation f (F y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (M.orientation_cont (hm y).1).comp hf.continuousAt
  by_contra! h
  obtain ⟨y,hy⟩ := intermediate_value_univ w z hc ⟨h,hz.le⟩
  exact (hm y).2.sign C (M.unit (hm y).1) hy

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
