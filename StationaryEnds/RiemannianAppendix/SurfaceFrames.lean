module

public import StationaryEnds.RiemannianAppendix.NormalAtlas

/-!
# Oriented tangent frames on a regular level

All local gauges use the normal given by the same defining
function. The coordinates of a tangent vector follow from the
three-dimensional alternating form.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace

namespace Cut.Surface

abbrev Basis2 := E3 × E3

structure Ortho (G : Bil3) (q : Basis2) : Prop where
  aa : G q.1 q.1 = 1
  ab : G q.1 q.2 = 0
  ba : G q.2 q.1 = 0
  bb : G q.2 q.2 = 1

structure Reference (n : E3) (q : Basis2) : Prop extends Ortho (innerSL ℝ) q where
  unit : ‖n‖ = 1
  first : ⟪n,q.1⟫ = 0
  second : ⟪n,q.2⟫ = 0
  oriented : triple n q.1 q.2 = 1

variable {n u v z : E3} {q : Basis2}

theorem expansion (n u v z : E3) :
    triple n u v • z = triple z u v • n + triple n z v • u + triple n u z • v := by
  ext i
  fin_cases i <;> simp [triple] <;> ring

theorem tangent_expansion (hn : ‖n‖ = 1) (hu : ⟪n,u⟫ = 0) (hv : ⟪n,v⟫ = 0)
    (hz : ⟪n,z⟫ = 0) (ht : triple n u v ≠ 0) :
    ∃ a b : ℝ, z = a • u + b • v := by
  have he := expansion n u v z
  rw [← inner_cross z,cross_tangent hn hu hv,real_inner_smul_right,
    real_inner_comm n z,hz,mul_zero,zero_smul,zero_add] at he
  refine ⟨(triple n u v)⁻¹ * triple n z v,(triple n u v)⁻¹ * triple n u z,?_⟩
  rw [← smul_smul,← smul_smul,← smul_add,← he,inv_smul_smul₀ ht]

variable {G : Bil3}

theorem Ortho.expand (h : Ortho G q) (hz : ∃ a b : ℝ, z = a • q.1 + b • q.2) :
    z = G q.1 z • q.1 + G q.2 z • q.2 := by
  obtain ⟨a,b,rfl⟩ := hz
  simp [h.aa,h.ab,h.ba,h.bb]

theorem Reference.expand (h : Reference n q) (hz : ⟪n,z⟫ = 0) :
    z = ⟪q.1,z⟫ • q.1 + ⟪q.2,z⟫ • q.2 :=
  h.toOrtho.expand (tangent_expansion h.unit h.first h.second hz
    (h.oriented ▸ one_ne_zero))

theorem Reference.cross_eq (h : Reference n q) : cross q.1 q.2 = n := by
  rw [cross_tangent h.unit h.first h.second,h.oriented,one_smul]

theorem Reference.second_eq (h : Reference n q) : q.2 = cross n q.1 := by
  symm
  rw [← h.cross_eq]
  have he : cross (cross q.1 q.2) q.1 = -cross q.1 (cross q.1 q.2) := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have haa : ⟪q.1,q.1⟫ = 1 := h.aa
  have hab : ⟪q.1,q.2⟫ = 0 := h.ab
  rw [he,triple_cross,haa,hab,zero_smul,one_smul,zero_sub,neg_neg]


def turn (q : Basis2) (c s : ℝ) : Basis2 :=
  (c • q.1 + s • q.2, (-s) • q.1 + c • q.2)

theorem Reference.cross_second (h : Reference n q) : cross n q.2 = -q.1 := by
  rw [h.second_eq,triple_cross,h.first,real_inner_self_eq_norm_sq,h.unit,
    one_pow,one_smul,zero_smul,zero_sub]

theorem cross_skew (a b n : E3) : ⟪a,cross n b⟫ = -⟪cross n a,b⟫ := by
  rw [inner_cross,real_inner_comm b (cross n a),inner_cross,triple,triple]
  ring

theorem Reference.switch (h : Reference n q) {p : Basis2} (hp : Reference n p) :
    let c := ⟪q.1,p.1⟫
    let s := ⟪q.2,p.1⟫
    c^2+s^2 = 1 ∧ p = turn q c s := by
  dsimp only
  have he := h.expand hp.first
  constructor
  · have hh : ⟪p.1,p.1⟫ = 1 := hp.aa
    conv_lhs at hh => lhs; rw [he]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at hh
    linarith
  refine Prod.ext he ?_
  have ha : ⟪q.1,p.2⟫ = -⟪q.2,p.1⟫ := by
    rw [hp.second_eq,cross_skew,← h.second_eq]
  have hb : ⟪q.2,p.2⟫ = ⟪q.1,p.1⟫ := by
    rw [hp.second_eq,cross_skew,h.cross_second,inner_neg_left,neg_neg]
  exact (h.expand hp.second).trans (by rw [ha,hb]; rfl)


theorem canonical (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (ht : ⟪n,u⟫ = 0) :
    Reference n (u,cross n u) := by
  have hh : ⟪cross n u,cross n u⟫ = 1 := by
    rw [cross_dot,ht,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hn,hu]
    norm_num
  refine ⟨⟨?_,cross_right n u,?_,hh⟩,hn,ht,cross_left n u,?_⟩
  · exact (real_inner_self_eq_norm_sq _).trans (by rw [hu,one_pow])
  · exact (real_inner_comm _ _).trans (cross_right n u)
  change triple n u (cross n u) = 1
  rw [triple_cyclic,triple_cyclic,← inner_cross]
  exact hh

def seed (n : E3) : E3 := if n 0 = 0 then ev 0 else ev 1

variable {N : E3 → E3} {x : E3}

theorem seed_ne (N : E3 → E3) (x : E3) :
    project N x (seed (N x)) ≠ 0 := by
  have he (i : Fin 3) : ev i ≠ 0 := fun h => by
    have hh := ev_norm i
    simp [h] at hh
  unfold seed project
  split_ifs with h
  · simpa [ev_left,h] using he 0
  intro hz
  rw [ev_left] at hz
  have ht := congrArg (fun v : E3 => v 0) hz
  have h₁ : N x 1 = 0 := by
    simp [ev] at ht
    exact ht.resolve_right h
  rw [h₁,zero_smul,sub_zero] at hz
  exact he _ hz


def reference (N : E3 → E3) (c x : E3) : Basis2 :=
  let a := ‖project N x c‖⁻¹ • project N x c
  (a,cross (N x) a)

theorem reference_basis (hn : ‖N x‖ = 1) {c : E3} (hc : project N x c ≠ 0) :
    Reference (N x) (reference N c x) := by
  apply canonical hn
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
  rw [real_inner_smul_right,real_inner_comm,project_normal hn,mul_zero]

theorem cross_formula (n u : E3) :
    cross n u = (InnerProductSpace.toDual ℝ E3).symm (volumeForm n u) := by
  apply (InnerProductSpace.toDual ℝ E3).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  change ⟪cross n u,v⟫ = triple n u v
  rw [real_inner_comm,inner_cross,triple_cyclic]

theorem reference_smooth (hn : ContDiffAt ℝ ∞ N x) {c : E3} (hc : project N x c ≠ 0) :
    ContDiffAt ℝ ∞ (reference N c) x := by
  have hp : ContDiffAt ℝ ∞ (fun y => project N y c) x :=
    contDiffAt_const.sub ((contDiffAt_const.inner ℝ hn).smul hn)
  have ha := ((hp.norm ℝ hc).inv (norm_ne_zero_iff.mpr hc)).smul hp
  unfold reference
  simp_rw [cross_formula]
  exact ha.prodMk ((InnerProductSpace.toDual ℝ E3).symm.contDiff.contDiffAt.comp x
    ((volumeForm.contDiff.contDiffAt.comp x hn).clm_apply ha))

end Cut.Surface

end StationaryEnds.RiemannianAppendix
