module

public import StationaryEnds.RiemannianAppendix.SurfaceFrames

/-!
# The positive map between orthonormal tangent frames

The inverse square root of the two-dimensional Gram matrix is
written using its trace and determinant. It rotates equivariantly
and has determinant equal to the reciprocal area ratio.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection

namespace Cut.Surface

def areaRatio (G : Bil3) (q : Basis2) := √(determinant2 G q.1 q.2)

def diagonal (G : Bil3) (q : Basis2) := G q.1 q.1 + G q.2 q.2

def scale (G : Bil3) (q : Basis2) :=
  areaRatio G q * √(diagonal G q + 2 * areaRatio G q)

def raw (G : Bil3) (q : Basis2) : Basis2 :=
  (((G q.2 q.2 + areaRatio G q) • q.1 + (-G q.1 q.2) • q.2),
   ((-G q.1 q.2) • q.1 + (G q.1 q.1 + areaRatio G q) • q.2))

def polar (G : Bil3) (q : Basis2) : Basis2 := (scale G q)⁻¹ • raw G q

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {x n : E3} {q : Basis2} (h : Reference n q)

include C h

theorem Reference.positive_first (x : E3) : 0 < g x q.1 q.1 := by
  apply C.pos
  intro he
  have hh := h.aa
  simp [he] at hh

theorem Reference.positive_second (x : E3) : 0 < g x q.2 q.2 := by
  apply C.pos
  intro he
  have hh := h.bb
  simp [he] at hh


theorem Reference.det_pos (x : E3) : 0 < determinant2 (g x) q.1 q.2 := by
  have hp := h.positive_first C x
  let u := g x q.1 q.1 • q.2 - g x q.1 q.2 • q.1
  have hu : u ≠ 0 := by
    intro he
    have hb : ⟪q.2,q.2⟫ = 1 := h.bb
    have ha : ⟪q.2,q.1⟫ = 0 := h.ba
    have hh := congrArg (inner ℝ q.2) he
    simp only [u,inner_sub_right,real_inner_smul_right,hb,ha,mul_one,mul_zero,sub_zero,
      inner_zero_right] at hh
    exact hp.ne' hh
  have he : g x u u = g x q.1 q.1 * determinant2 (g x) q.1 q.2 := by
    simp only [u,determinant2,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,C.symm x q.2 q.1]
    ring
  exact pos_of_mul_pos_right (he ▸ C.pos x _ hu) hp.le

theorem Reference.area_pos (x : E3) : 0 < areaRatio (g x) q :=
  sqrt_pos.mpr (h.det_pos C x)

theorem Reference.area_sq (x : E3) :
    (areaRatio (g x) q)^2 = g x q.1 q.1 * g x q.2 q.2 - g x q.1 q.2 ^ 2 :=
  sq_sqrt (h.det_pos C x).le

theorem Reference.scale_pos (x : E3) : 0 < scale (g x) q := by
  have h₁ := h.positive_first C x
  have h₂ := h.positive_second C x
  have h₃ := h.area_pos C x
  unfold scale diagonal
  positivity


theorem Reference.scale_sq (x : E3) :
    scale (g x) q ^ 2 = areaRatio (g x) q ^ 2 *
      (g x q.1 q.1 + g x q.2 q.2 + 2*areaRatio (g x) q) := by
  have h₁ := h.positive_first C x
  have h₂ := h.positive_second C x
  have h₃ := h.area_pos C x
  rw [scale,diagonal,mul_pow,sq_sqrt (by positivity)]

theorem Reference.polar_ortho (x : E3) : Ortho (g x) (polar (g x) q) := by
  have hs := h.scale_pos C x
  have he := h.area_sq C x
  have ha : g x (raw (g x) q).1 (raw (g x) q).1 = scale (g x) q ^ 2 := by
    rw [h.scale_sq C]
    simp only [raw,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,C.symm x q.2 q.1]
    linear_combination -(g x q.2 q.2 + 2*areaRatio (g x) q) * he
  have hb : g x (raw (g x) q).2 (raw (g x) q).2 = scale (g x) q ^ 2 := by
    rw [h.scale_sq C]
    simp only [raw,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,C.symm x q.2 q.1]
    linear_combination -(g x q.1 q.1 + 2*areaRatio (g x) q) * he
  have hh : g x (raw (g x) q).1 (raw (g x) q).2 = 0 := by
    simp only [raw,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,C.symm x q.2 q.1]
    linear_combination g x q.1 q.2 * he
  constructor
  · simp [polar,ha]
    field_simp
  · simp [polar,hh]
  · rw [C.symm]
    simp [polar,hh]
  · simp [polar,hb]
    field_simp


omit C h in
theorem triple_change (n u v : E3) (a b c t : ℝ) :
    triple n (a • u + b • v) (c • u + t • v) = (a*t-b*c)*triple n u v := by
  simp [triple]
  ring

theorem Reference.polar_area (x : E3) :
    areaRatio (g x) q * triple n (polar (g x) q).1 (polar (g x) q).2 = 1 := by
  have hh : areaRatio (g x) q * triple n (raw (g x) q).1 (raw (g x) q).2 =
      scale (g x) q ^ 2 := by
    dsimp only [raw]
    rw [triple_change,h.oriented,h.scale_sq C]
    linear_combination -(areaRatio (g x) q) * h.area_sq C x
  have hs := h.scale_pos C x
  simp only [polar,Prod.smul_fst,Prod.smul_snd,← volumeForm_apply,map_smul,smul_apply,smul_eq_mul]
  simp only [volumeForm_apply]
  field_simp
  exact hh

omit C in
theorem Reference.polar_tangent (G : Bil3) :
    ⟪n,(polar G q).1⟫ = 0 ∧ ⟪n,(polar G q).2⟫ = 0 := by
  simp [polar,raw,inner_add_right,real_inner_smul_right,h.first,h.second]


variable {c s : ℝ}

omit h in
theorem ratio_turn (x : E3) (q : Basis2) (hc : c^2+s^2 = 1) :
    areaRatio (g x) (turn q c s) = areaRatio (g x) q := by
  dsimp only [turn,areaRatio]
  rw [determinant_change _ _ (C.symm x _ _),show c*c-s*(-s) = 1 by linarith,
    one_pow,one_mul]

omit h in
theorem scale_turn (x : E3) (q : Basis2) (hc : c^2+s^2 = 1) :
    scale (g x) (turn q c s) = scale (g x) q := by
  have he : diagonal (g x) (turn q c s) = diagonal (g x) q := by
    simp only [diagonal,turn,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    linear_combination (g x q.1 q.1 + g x q.2 q.2) * hc
  rw [scale,scale,ratio_turn C x q hc,he]

omit h in
theorem raw_turn (x : E3) (q : Basis2) (hc : c^2+s^2 = 1) :
    raw (g x) (turn q c s) = turn (raw (g x) q) c s := by
  rw [raw,ratio_turn C x q hc]
  apply Prod.ext
  · ext i
    simp only [raw,turn,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,C.symm x q.2 q.1,
      PiLp.add_apply,PiLp.smul_apply]
    linear_combination ((c*g x q.2 q.2 - s*g x q.1 q.2)*q.1 i +
      (s*g x q.1 q.1 - c*g x q.1 q.2)*q.2 i) * hc

  ext i
  simp only [raw,turn,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,C.symm x q.2 q.1,
    PiLp.add_apply,PiLp.smul_apply]
  linear_combination ((-s*g x q.2 q.2 - c*g x q.1 q.2)*q.1 i +
    (c*g x q.1 q.1 + s*g x q.1 q.2)*q.2 i) * hc

omit h in
theorem polar_turn (x : E3) (q : Basis2) (hc : c^2+s^2 = 1) :
    polar (g x) (turn q c s) = turn (polar (g x) q) c s := by
  rw [polar,scale_turn C x q hc,raw_turn C x q hc,polar]
  simp only [turn,Prod.smul_fst,Prod.smul_snd]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_add] <;> module


omit h in
theorem polar_smooth {Q : E3 → Basis2}
    (hp : Reference n (Q x)) (hq : ContDiffAt ℝ ∞ Q x) :
    ContDiffAt ℝ ∞ (fun y => polar (g y) (Q y)) x := by
  have h₁ := hp.positive_first C x
  have h₂ := hp.positive_second C x
  have h₃ := hp.area_pos C x
  have ha := (C.smooth.contDiffAt.clm_apply hq.fst).clm_apply hq.fst
  have hb := (C.smooth.contDiffAt.clm_apply hq.snd).clm_apply hq.snd
  have hc := (C.smooth.contDiffAt.clm_apply hq.fst).clm_apply hq.snd
  have hr : ContDiffAt ℝ ∞ (fun y => areaRatio (g y) (Q y)) x :=
    ((ha.mul hb).sub (hc.pow 2)).sqrt (hp.det_pos C x).ne'
  have hs : ContDiffAt ℝ ∞ (fun y => scale (g y) (Q y)) x :=
    hr.mul (((ha.add hb).add ((contDiffAt_const (c := (2:ℝ))).mul hr)).sqrt
      (by dsimp; positivity))
  exact (hs.inv (hp.scale_pos C x).ne').smul
    ((((hb.add hr).smul hq.fst).add (hc.neg.smul hq.snd)).prodMk
      ((hc.neg.smul hq.fst).add ((ha.add hr).smul hq.snd)))

end Cut.Surface

end StationaryEnds.RiemannianAppendix
