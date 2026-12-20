module

public import StationaryEnds.RiemannianAppendix.BlowdownColumnLimit

/-!
# Round columns on Euclidean three-space

The induced angular metric, including its curvature defined through
the Levi-Civita connection, realizes the limiting hypotheses on every
positive divergent sequence of Euclidean scales.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Chart

namespace Round

variable {S : ℕ → ℝ}

def flatConn : MetricConnection (fun _ => flatMetric) where
  Γ := 0
  smooth := contDiff_const
  smoothΓ := contDiff_const
  symm := physical_euclidean.symm
  pos := physical_euclidean.pos
  torsion := by simp
  metric := by simp

lemma curvature_zero (x u v w : E3) : flatConn.curvature x u v w = 0 := by
  simp [MetricConnection.curvature,flatConn]

def column (hs : ∀ n, 0 < S n) (x : Round) :
    Column (Homeomorph.refl E3) 0 (fun _ => flatMetric) S (fun n => dil (S n)) x where
  e := normalDisk x
  origin := normalDisk_zero x
  cont := continuous_normalDisk x
  normal := disk_balls x
  H := H x
  slice t ht :=
    { param := parametrization hs x t ht
      bounded := bounded hs x ht
      pos := (rays hs x).pos t ht
      gauss := (rays hs x).gauss t ht
      radius := (rays hs x).radius t ht }
  unit := (rays hs x).unit

lemma flat_R (hs : ∀ n, 0 < S n) (hS : Tendsto S atTop atTop) (x : Round)
    (a b c : E3) : R (H x 1) 0 a b c = 0 := by
  let A := (column hs x).slice 1 band_one
  obtain ⟨Z,hZ,V,hV,h⟩ := eventually_prod_iff.mp (A.regular flatConn.smooth hS)
  obtain ⟨n,hn⟩ := hZ.exists
  have hr : ∀ᶠ u in 𝓝 (0:E3), RegularAt (dil (S n) ∘ normalMap 1 (normalDisk x)) u :=
    h hn (mem_of_mem_nhds hV)
  have hh := natural flatConn (hs n) hr a b c
  rw [dil_metric (hs n),curvature_zero] at hh
  exact hr.self_of_nhds.2 (hh.trans (map_zero _).symm)

lemma column_curvature (hs : ∀ n, 0 < S n) (hS : Tendsto S atTop atTop) (x : Round) :
    (column hs x).curvature = 1 := by
  let A := column hs x
  let P := A.slice 1 band_one
  have hs' : A.Saturated := fun _ ht => H_density x (band_pos ht)
  have hd := P.angular_det flatConn one_pos (hs' _ band_one)
  have hh : Ric (A.H 1) 0 (base 0) (base 0) = 0 := by
    change Ric (H x 1) 0 _ _ = 0
    simp [Ric,flat_R hs hS]
  have hr := P.radial flatConn one_pos hS
  obtain ⟨h₁,h₂,_⟩ := Radial.rigidity hr (A.mean flatConn hS hs' band_one)
    (by rw [hd]; norm_num) hh.ge
  have he := Radial.gauss hr (A.flat flatConn) h₁ h₂
  change K (H x 1) = dual 1 (R (H x 1) 0 _ _ _) + 1 at he
  change K (H x 1) = 1
  simpa only [flat_R hs hS,map_zero,zero_add] using he

lemma link_for (κ : Round → ℝ) (hk : ∀ y, κ y = 1) :
    ∃ L : PolarLink Round κ, L.Minimizing ∧ L.ArcLength ∧ PolarAtlas L normalDisk := by
  rw [show κ = (fun _ => 1) from funext hk]
  exact ⟨link,minimizing,arc,atlas⟩

theorem columnCompactness :
    ColumnCompactness volume (Homeomorph.refl E3) 0 (fun _ => flatMetric) := by
  intro a _ S p hS hp
  have hs : ∀ n, 0 < S n := fun n => (hp n).1
  let hm := smoothLimit (p := p) hs (fun n => by simpa using (hp n).2.1)
  obtain ⟨L,hL,ha,hd⟩ := link_for _ (column_curvature hs hS)
  refine ⟨id,strictMono_id,⟨?_⟩⟩
  exact { link := Round
          U := fun n => dil (S n)
          inj := hm.inj
          pointed := hm.pointed
          column := column hs
          L := L
          minimizing := hL
          arc := ha
          atlas := hd }

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
