module

public import StationaryEnds.Completeness.Conservation

/-!
# Bounded spatial travel in finite affine time

Assume the squared lapse grows at most linearly in orbit distance.
Maximizing the orbit speed along a finite trajectory yields a scalar
quadratic inequality. Its bound is uniform for locally bounded initial
data and time scales.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Spacetime

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open ContinuousLinearMap

variable {g : E3 → Bil3} {v : E3 → ℝ} {A : Form} (S : Field g v A)


variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {V L k t : ℝ} {z : ℝ → State}

def radial (Φ : E3 ≃ₜ X) (o : X) (p : State) := dist (Φ p.1.2) o

def orbitSpeed (g : E3 → Bil3) (p : State) := normAt g (p.1.2,p.2.2)

lemma radial_continuous (Φ : E3 ≃ₜ X) (o : X) : Continuous (radial Φ o) :=
  (Φ.continuous.comp continuous_fst.snd).dist continuous_const

include S in
lemma Field.orbitSpeed_continuous : Continuous (orbitSpeed g) :=
  S.C.continuous_normAt.comp (continuous_fst.snd.prodMk continuous_snd.snd)

structure Controlled (B : Event → Bil) (Φ : E3 ≃ₜ X) (o : X) (p : State) (L : ℝ) : Prop where
  radial_le : radial Φ o p ≤ L
  momentum_le : |momentum B p| ≤ L
  energy_le : |energy B p| ≤ L

def LinearGrowth (Φ : E3 ≃ₜ X) (o : X) (v : E3 → ℝ) (V : ℝ) : Prop :=
  ∀ x, v x ≤ V * (1 + dist (Φ x) o)

include S in
lemma Field.speed_sq {p : State} (hv : LinearGrowth Φ o v V)
    (hp : |momentum (metric g v A) p| ≤ L) (he : |energy (metric g v A) p| ≤ L) :
    orbitSpeed g p ^ 2 ≤ (L^2 + L*V) * (1 + radial Φ o p) := by
  have h₀ := le_trans (abs_nonneg _) hp
  rw [orbitSpeed,normAt,Real.sq_sqrt (nonneg (C := S.C) _ _),
    spatial_speed (A := A) S.lapse p]
  have hm : momentum (metric g v A) p ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hp _
  have hh := mul_le_mul ((le_abs_self _).trans he) (hv p.1.2) (S.lapse _).le h₀
  unfold radial
  linarith only [hm,hh,mul_nonneg (sq_nonneg L) (dist_nonneg (x := Φ p.1.2) (y := o))]

lemma scaled_position {B : Event → Bil} (hz : HasDerivAt z (k • spray B (z t)) t) :
    HasDerivAt (fun s => (z s).1.2) (k • (z t).2.2) t :=
  (snd ℝ ℝ E3).hasFDerivAt.comp_hasDerivAt t (scaled_tangent hz)

variable [MeasurableSpace X] {μ : Measure X}

lemma radial_bound {B : Event → Bil} (h : Physical μ Φ g) {M : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hz : ∀ s ∈ Icc 0 t, HasDerivAt z (k • spray B (z s)) s)
    (hM : ∀ s ∈ Icc 0 t, orbitSpeed g (z s) ≤ M) (hk : |k| ≤ L)
    (h₀ : radial Φ o (z 0) ≤ L) : radial Φ o (z t) ≤ L + L*M := by
  have hc : ContinuousOn z (Icc 0 t) := fun s hs =>
    (hz s hs).continuousAt.continuousWithinAt
  have hp : IndexForm.Admissible 0 t (fun s => (z s).1.2) (fun s => k • (z s).2.2) :=
    ⟨fun _ hs => scaled_position (hz _ hs),(continuousOn_const (c := k)).smul hc.snd.snd⟩
  have hh := h.segment_length ht.1 hp
  have hm : (∫ s in (0:ℝ)..t, √(g (z s).1.2 (k • (z s).2.2) (k • (z s).2.2))) ≤
      ∫ _s in (0:ℝ)..t, L*M := by
    refine intervalIntegral.integral_mono_on ht.1
      ((Physical.speed_cont h.smooth.continuous hp).intervalIntegrable_of_Icc ht.1)
      intervalIntegrable_const fun s hs => ?_
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg k),
      Real.sqrt_sq_eq_abs]
    exact mul_le_mul hk (hM s hs) (Real.sqrt_nonneg _) ((abs_nonneg _).trans hk)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
  have hm₀ : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM _ (left_mem_Icc.mpr ht.1))
  have hd := hh.trans (hm.trans (mul_le_of_le_one_left
    (mul_nonneg ((abs_nonneg _).trans hk) hm₀) ht.2))
  rw [add_comm]
  exact (dist_triangle _ (Φ (z 0).1.2) _).trans (add_le_add hd h₀)

def speedBound (L V : ℝ) := 1 + (L^2+L*V)*(1+2*L)

lemma speedBound_nonneg (hL : 0 ≤ L) (hV : 0 ≤ V) : 0 ≤ speedBound L V := by
  unfold speedBound
  positivity

lemma quadratic_bound {M : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hM : M^2 ≤ (L^2+L*V)*(1 + (L + L*M))) : M ≤ speedBound L V := by
  unfold speedBound
  rcases le_or_gt M 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hs : 1 + (L + L*M) ≤ (1+2*L)*M := by nlinarith
  have ht := hM.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [sq,← mul_assoc] at ht
  exact le_of_mul_le_mul_right ht (zero_lt_one.trans h)

include S in
theorem Field.bounds (h : Physical μ Φ g) (hV : 0 ≤ V) (hv : LinearGrowth Φ o v V)
    (ht : t ∈ Icc (0:ℝ) 1)
    (hz : ∀ s ∈ Icc 0 t, HasDerivAt z (k • spray (metric g v A) (z s)) s)
    (hk : |k| ≤ L) (h₀ : Controlled (metric g v A) Φ o (z 0) L) :
    ∀ s ∈ Icc 0 t, orbitSpeed g (z s) ≤ speedBound L V ∧
      radial Φ o (z s) ≤ L + L*speedBound L V := by
  have hc : ContinuousOn z (Icc 0 t) := fun s hs =>
    (hz s hs).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1)
    (S.orbitSpeed_continuous.comp_continuousOn hc)
  have hL := (abs_nonneg _).trans hk
  have hd := radial_bound (M := orbitSpeed g (z r)) h
    ⟨hr.1,hr.2.trans ht.2⟩ (fun _ hs => hz _ (Icc_subset_Icc le_rfl hr.2 hs))
    (fun _ hs => hm (Icc_subset_Icc le_rfl hr.2 hs)) hk h₀.radial_le
  have he := S.conserved hr.1 (fun _ hs => hz _ (Icc_subset_Icc le_rfl hr.2 hs))
  have hh := S.speed_sq (L := L) (p := z r) hv
    (by rw [he.1]; exact h₀.momentum_le) (by rw [he.2]; exact h₀.energy_le)
  have hb := quadratic_bound hL hV (hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hd 1) (by positivity)))
  intro s hs
  exact ⟨(hm hs).trans hb,radial_bound h ⟨hs.1,hs.2.trans ht.2⟩
    (fun _ h' => hz _ (Icc_subset_Icc le_rfl hs.2 h'))
    (fun _ h' => (hm (Icc_subset_Icc le_rfl hs.2 h')).trans hb) hk h₀.radial_le⟩

end StationaryEnds.Completeness.Spacetime
