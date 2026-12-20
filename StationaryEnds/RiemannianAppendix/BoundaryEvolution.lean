module

public import StationaryEnds.RiemannianAppendix.ProfileJets

/-!
# The Dirichlet problem for a small acceleration

The Green operator for the second derivative on the unit interval has
norm at most two as a map to the position and velocity together. A
uniformly small acceleration therefore produces a smooth family of
connecting curves with controlled dependence on the endpoints.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.BoundaryEvolution

open Set Filter Topology Metric Evolutions
open scoped ContDiff

abbrev I := Icc (0:ℝ) 1
def start : I := ⟨0,left_mem_Icc.mpr zero_le_one⟩
def stop : I := ⟨1,right_mem_Icc.mpr zero_le_one⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def straight (p : E × E) : C(I,E × E) :=
  ⟨fun t => (p.1 + (t:ℝ) • (p.2-p.1),p.2-p.1),by fun_prop⟩

theorem straight_bound (p : E × E) (t : I) :
    ‖(straight p t).1‖ ≤ ‖p‖ := by
  have he : (straight p t).1 = (1-t.1) • p.1 + t.1 • p.2 := by
    change p.1 + t.1 • (p.2-p.1) = _
    rw [smul_sub,sub_smul,one_smul]; abel
  have hp : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hp' : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg t.2.1,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left hp' t.2.1)).trans_eq (by ring)

theorem straight_norm (p : E × E) : ‖straight p‖ ≤ 2 * ‖p‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [Prod.norm_def]
  refine max_le ((straight_bound p t).trans (by linarith [norm_nonneg p])) ?_
  apply (norm_sub_le p.2 p.1).trans
  rw [Prod.norm_def,two_mul]
  exact add_le_add (le_max_right _ _) (le_max_left _ _)

def straightL : (E × E) →L[ℝ] C(I,E × E) := by
  let L : (E × E) →ₗ[ℝ] C(I,E × E) := {
    toFun := straight
    map_add' := by
      intro p q
      ext t <;> simp [straight, add_sub_add_comm,smul_add]
      abel
    map_smul' := by
      intro c p
      ext t <;> simp [straight,smul_sub,smul_add,smul_comm _ c] }
  exact L.mkContinuous 2 straight_norm

theorem straight_smooth : ContDiff ℝ ∞ (straight (E := E)) :=
  (straightL (E := E)).contDiff

theorem straight_delta (p q : E × E) : ‖straight p - straight q‖ ≤ 2 * ‖p-q‖ := by
  change ‖straightL p - straightL q‖ ≤ _
  rw [← map_sub]
  exact straight_norm _

variable [CompleteSpace E]

def prim : C(I,E) →L[ℝ] C(I,E) := primitive zero_le_one

theorem prim_bound (f : C(I,E)) : ‖prim f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  have hb (x : ℝ) (_ : x ∈ uIoc 0 t.1) :
      ‖clipped zero_le_one f x‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg t.2.1] at hh
  exact hh.trans (mul_le_of_le_one_right (norm_nonneg _) t.2.2)

theorem prim_zero (f : C(I,E)) : prim f start = 0 := by
  rw [prim,primitive_apply]
  exact intervalIntegral.integral_same

theorem primConst (a : E) (t : I) :
    prim (ContinuousMap.const I a) t = t.1 • a := by
  rw [prim,primitive_apply]
  simp [clipped]

def correction (f : C(I,E)) :=
  prim f - ContinuousMap.const I (prim (prim f) stop)

theorem correction_norm (f : C(I,E)) : ‖correction f‖ ≤ 2 * ‖f‖ := by
  unfold correction
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  refine add_le_add (prim_bound f) ?_
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun _ => ((prim (prim f)).norm_coe_le_norm stop).trans
    ((prim_bound _).trans (prim_bound _))

theorem correction_stop (f : C(I,E)) : prim (correction f) stop = 0 := by
  rw [correction, map_sub, ContinuousMap.sub_apply,primConst]
  simp [stop]

def green (f : C(I,E)) : C(I,E × E) :=
  ⟨fun t => (prim (correction f) t,correction f t),
    (prim (correction f)).continuous.prodMk (correction f).continuous⟩

theorem green_bound (f : C(I,E)) : ‖green f‖ ≤ 2 * ‖f‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [Prod.norm_def]
  apply max_le
  · exact ((prim (correction f)).norm_coe_le_norm _).trans
      ((prim_bound _).trans (correction_norm _))
  · exact ((correction f).norm_coe_le_norm _).trans (correction_norm _)

theorem correction_add (f g : C(I,E)) :
    correction (f+g) = correction f + correction g := by
  ext t
  simp [correction]
  abel

theorem correction_smul (a : ℝ) (f : C(I,E)) :
    correction (a • f) = a • correction f := by
  ext t
  simp [correction,smul_sub]

def greenL : C(I,E) →L[ℝ] C(I,E × E) := by
  let L : C(I,E) →ₗ[ℝ] C(I,E × E) := {
    toFun := green
    map_add' := by
      intro f g
      ext t <;> simp [green,correction_add]
    map_smul' := by
      intro a f
      ext t <;> simp [green,correction_smul] }
  exact L.mkContinuous 2 green_bound

theorem norm_greenL : ‖greenL (E := E)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) green_bound

def extension (f : C(I,E)) (t : ℝ) := ∫ s in (0:ℝ)..t, clipped zero_le_one f s

theorem extension_deriv (f : C(I,E)) (t : I) : HasDerivAt (extension f) (f t) t.1 := by
  have hc := continuous_clipped zero_le_one f
  have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t.1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : clipped zero_le_one f t.1 = f t := by
    rw [clipped,projIcc_of_mem zero_le_one t.2]
  exact hh.congr_deriv he

theorem extension_eq (f : C(I,E)) (t : I) : extension f t = prim f t := rfl

def path (p : E × E) (f : C(I,E)) (t : ℝ) :=
  p.1 + t • (p.2 - p.1) + extension (correction f) t

def speed (p : E × E) (f : C(I,E)) (t : ℝ) :=
  p.2 - p.1 + (extension f t - prim (prim f) stop)

theorem extended_pair (p : E × E) (f : C(I,E)) (t : I) :
    (path p f t.1,speed p f t.1) = (straight p + green f) t := rfl

theorem path_start (p : E × E) (f : C(I,E)) : path p f 0 = p.1 := by
  simp [path,extension]

theorem path_stop (p : E × E) (f : C(I,E)) : path p f 1 = p.2 := by
  have he : extension (correction f) 1 = 0 := correction_stop f
  rw [path,he,one_smul]
  abel

theorem path_deriv (p : E × E) (f : C(I,E)) (t : I) :
    HasDerivAt (path p f) (speed p f t) t.1 := by
  have hh := (((hasDerivAt_id' t.1).smul_const (p.2-p.1)).const_add p.1).add
    (extension_deriv (correction f) t)
  rw [one_smul] at hh
  exact hh

theorem speed_deriv (p : E × E) (f : C(I,E)) (t : I) :
    HasDerivAt (speed p f) (f t) t.1 :=
  ((extension_deriv f t).sub_const _).const_add _

/-- The mixed position-velocity curve and its dependence on both
endpoints. The force is a function on phase space. -/
structure Family (A : C(E × E,E)) where
  Y : E × E → C(I,E × E)
  smooth : ContDiff ℝ ∞ Y
  equation : ∀ p, Y p = straight p + green (A.comp (Y p))
  close : ∀ p, ‖Y p - straight p‖ ≤ 1/16
  difference : ∀ p q, ‖(Y p - straight p) - (Y q - straight q)‖ ≤ (1/4) * ‖p-q‖
  bounds : ∀ k : ℕ, ∀ D : ℝ, 1 ≤ D → (∀ v, JetAt k D A v) →
        ∀ p : E × E, JetAt k D straight p → JetAt k (JetAt.solutionBound (2*D) k) Y p

theorem family {A : C(E × E,E)} (hs : ContDiff ℝ ∞ A)
    (hb : ∀ x, JetAt 1 (1/32) A x) : Nonempty (Family A) := by
  obtain ⟨Y,hy,he,hc,hd,hj⟩ :=
    profile_equation hs hb (norm_greenL (E := E)) straight_smooth
  refine ⟨⟨Y,hy,he,hc,fun p q => (hd p q).trans ?_,hj⟩⟩
  linarith [straight_delta p q]

end StationaryEnds.RiemannianAppendix.BoundaryEvolution
