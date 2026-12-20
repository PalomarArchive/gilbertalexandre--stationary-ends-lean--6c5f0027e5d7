module

public import StationaryEnds.RiemannianAppendix.CalibrationLength
public import StationaryEnds.RiemannianAppendix.FaceMetric

/-!
# Length and Lipschitz geometry of the incoming torus

The cut-face distance is defined by chains of smooth arcs. Restrictions
of each arc give unit traces. This proves that the face is a length
space and that its inclusion into the compact region has the stated
scale factor.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection

variable {X Q : Type*} [MetricSpace X] [MetricSpace Q] {S : Set X} {A : Set Q}
    {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {C : MetricConnection g}
    {γ : ℝ → E3} {a b R L : ℝ} {x y : X}

theorem part_route (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Φ (γ t) ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    FaceRoute g Φ S (Φ (γ a)) (Φ (γ b)) (∫ t in a..b, normAt g (γ t,deriv γ t)) := by
  let p := fun t => a + (b-a)*t
  have hp : MapsTo p (Icc 0 1) (Icc 0 1) := by
    rintro t ⟨ht,ht'⟩
    constructor <;> unfold p <;> nlinarith
  have hm (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 (γ ∘ p) t :=
    (hc _ (hp ht)).comp t (by unfold p; fun_prop)
  have hh : arcLength g (γ ∘ p) = ∫ t in a..b, normAt g (γ t,deriv γ t) := by
    let f := fun t => normAt g (γ t,deriv γ t)
    have he : EqOn (fun t => normAt g ((γ ∘ p) t,deriv (γ ∘ p) t))
        (fun t => (b-a)*f (p t)) (uIcc (0:ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hd : HasDerivAt p (b-a) t := by
        simpa [p] using (((hasDerivAt_id' t).const_mul (b-a)).const_add a)
      have hq := ((hc _ (hp ht)).differentiableAt one_ne_zero).hasDerivAt.scomp t hd
      change normAt g ((γ ∘ p) t,deriv (γ ∘ p) t) = (b-a)*f (p t)
      rw [show deriv (γ ∘ p) t = _ from hq.deriv,normAt_smul (sub_nonneg.mpr hab)]
      rfl
    rw [arcLength,intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul]
    simpa [p,f,smul_eq_mul] using intervalIntegral.smul_integral_comp_add_mul
      (a := 0) (b := 1) f (b-a) a
  simpa [hh,p,Function.comp_apply] using
    FaceRoute.arc (g := g) (Φ := Φ) (γ ∘ p) hm (fun _ ht => hs _ (hp ht))

theorem route_trace (C : MetricConnection g) (_hR : 0 < R)
    (u : X → Q) (hm : MapsTo u S A)
    (hu : ∀ x ∈ S, ∀ y ∈ S, ∀ l, FaceRoute g Φ S x y l → dist (u x) (u y) ≤ l/R)
    (h : FaceRoute g Φ S x y L) :
    UnitTrace A (u x) (u y) (L/R) := by
  induction h with
  | point hx => rw [zero_div]; exact UnitTrace.refl (hm hx)
  | rev _ ih => exact ih.rev
  | add _ _ ih ik => rw [add_div]; exact ih.add ik
  | arc γ hc hsur =>
    let f := fun t => normAt g (γ t,deriv γ t)
    let l := fun t => (∫ r in (0:ℝ)..t, f r)/R
    have hi := FaceRoute.arc_integrable C hc
    have hm' : MapsTo (u ∘ Φ ∘ γ) (Icc (0:ℝ) 1) A := fun t ht => hm (hsur t ht)
    have hl : ContinuousOn l (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one,l,f] using
        (intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff' (by finiteness)).mp hi)).div_const R
    have h₀ (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) (hst : s ≤ t) :
        dist ((u ∘ Φ ∘ γ) s) ((u ∘ Φ ∘ γ) t) ≤ l t-l s := by
      have hi₁ := hi.mono_set (show uIcc 0 s ⊆ uIcc (0:ℝ) 1 by
        rw [uIcc_of_le hs.1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hs.2)
      have hi₂ := hi.mono_set (show uIcc s t ⊆ uIcc (0:ℝ) 1 by
        rw [uIcc_of_le hst,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs.1 ht.2)
      unfold l f
      rw [← sub_div,← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,add_sub_cancel_left]
      exact hu _ (hsur _ hs) _ (hsur _ ht) _ (part_route hc hsur hs.1 hst ht.2)
    simpa [l,f,arcLength] using
      unit_chord hm' hl h₀ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem trace_path (h : UnitTrace S x y L) :
    ∃ q : ℝ → X, ContinuousOn q (Icc 0 1) ∧ q 0 = x ∧ q 1 = y ∧
      eVariationOn q (Icc 0 1) ≤ ENNReal.ofReal L := by
  obtain ⟨hl,p,-,rfl,rfl,hp⟩ := h
  let q := fun t => p (t*L)
  have hs (s t : ℝ) : dist (q s) (q t) ≤ L*dist s t := by
    have hh := hp (s*L) (t*L)
    rw [← sub_mul,abs_mul,abs_of_nonneg hl,mul_comm |s-t| L,← Real.dist_eq] at hh
    exact hh
  have hc : LipschitzWith L.toNNReal q := LipschitzWith.of_dist_le_mul
    (by simpa [Real.coe_toNNReal _ hl] using hs)
  refine ⟨q,hc.continuous.continuousOn,by simp [q],by simp [q],?_⟩
  simpa using variation_bound (p := q) (u := fun t => L*t)
    (fun s _ t _ hst => by
      simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),mul_sub] using hs t s)

variable [MeasurableSpace X] [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  {μ : Measure X} {o : X} {D w : ℝ} {T : RegularCut o R a D w} {P : Side T.core}

def facepoint (B : MetricFace C Φ μ P) (x : X) (hx : x ∈ frontier P.U) : B.Point :=
  ⟨Φ.symm x,by simpa⟩

theorem face_intrinsic (B : MetricFace C Φ μ P) : Intrinsic B.Point := by
  classical
  intro p q ε hε
  let u : X → B.Point := fun x => if hx : x ∈ frontier P.U then facepoint B x hx else p
  have hu (x : X) (hx : x ∈ frontier P.U) : Φ (u x).x = x := by
    simp only [u,hx,↓reduceDIte,facepoint,Φ.apply_symm_apply]
  have he (p : B.Point) : u (Φ p.x) = p := by
    cases p with
    | mk x hx => simp only [u,hx,↓reduceDIte,facepoint,Φ.symm_apply_apply]
  have hlt : sInf {l | FaceRoute g Φ (frontier P.U) (Φ p.x) (Φ q.x) l} <
      (dist p q + ε) * R := by
    rw [← div_lt_iff₀ B.scale,← B.F.distance_eq B.scale B.regular p.mem q.mem]
    exact lt_add_of_pos_right (dist p q) hε
  have hn : {l | FaceRoute g Φ (frontier P.U) (Φ p.x) (Φ q.x) l}.Nonempty :=
    B.F.route B.scale B.regular p.mem q.mem
  obtain ⟨l,hl,hl'⟩ := exists_lt_of_csInf_lt hn hlt
  change FaceRoute g Φ (frontier P.U) (Φ p.x) (Φ q.x) l at hl
  have hlen := route_trace C B.scale u (mapsTo_univ _ _) (fun x hx y hy l hh => by
    rw [B.physical_distance,hu x hx,hu y hy]
    exact B.F.distance_le B.scale B.regular B.physical hx hy hh) hl
  rw [he,he] at hlen
  obtain ⟨p',hc,h₀,h₁,hv⟩ := trace_path hlen
  exact ⟨p',hc,h₀,h₁,hv.trans (ENNReal.ofReal_le_ofReal ((div_lt_iff₀ B.scale).mpr hl').le)⟩

def face_base (U : LengthDomain Φ (closure P.U) 1) (B : MetricFace C Φ μ P) (p : B.Point) :=
  (compactDomain U).π (Φ p.x)

theorem face_base_lip (U : LengthDomain Φ (closure P.U) 1) (B : MetricFace C Φ μ P) :
    LipschitzWith R.toNNReal (face_base U B) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ B.scale.le,B.physical_distance,
    B.F.distance_eq B.scale B.regular p.mem q.mem,mul_div_cancel₀ _ B.scale.ne']
  have hn : {l | FaceRoute g Φ (frontier P.U) (Φ p.x) (Φ q.x) l}.Nonempty :=
    B.F.route B.scale B.regular p.mem q.mem
  apply le_csInf hn
  intro l hl
  change FaceRoute g Φ (frontier P.U) (Φ p.x) (Φ q.x) l at hl
  have ht := route_trace C one_pos id (show MapsTo id (frontier P.U) (closure P.U)
    from fun _ h => frontier_subset_closure h) (fun x _ y _ l h => by
      rw [div_one]; exact FaceRoute.lower B.physical h) hl
  rw [div_one,id_eq,id_eq] at ht
  refine compact_distance U ?_
  have he (p : B.Point) : (compactDomain U).i (face_base U B p) = Φ p.x :=
    (compactDomain U).inv (by rw [compact_range]; exact frontier_subset_closure p.mem)
  rwa [he,he]

end StationaryEnds.RiemannianAppendix.Cut.Calibration
