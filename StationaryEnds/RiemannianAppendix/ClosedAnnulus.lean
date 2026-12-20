module

public import StationaryEnds.RiemannianAppendix.BlowdownAssembly

/-!
# Closed annulus embeddings from the extended smooth shells

Keeping the enlarged open shell provides both a smooth inverse at the
boundary and an embedding of the closed model annulus. Radial control
places the centers and the full two overlap bands inside that model.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Blowdown

/-- The compact model used in Proposition 17. -/
def standardAnnulus : Set E3 := {z | ‖z‖ ∈ Icc (1/8 : ℝ) 16}

theorem standardAnnulus_compact : IsCompact standardAnnulus := by
  refine (isCompact_closedBall (0:E3) 16).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  exact fun x hx => mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2)

theorem standardAnnulus_subset : standardAnnulus ⊆ shell :=
  fun _ hx => shell_closed_core hx

/-- Smooth invertibility on a neighborhood and an actual closed embedding. -/
structure RegularShell (e : ShellChart) : Prop where
  source : e.F.source = shell
  forward : ∀ z ∈ e.F.source, ContDiffAt ℝ ∞ e.F z
  inverse : ∀ x ∈ e.F.target, ContDiffAt ℝ ∞ e.F.symm x
  embedding : Topology.IsClosedEmbedding (fun z : standardAnnulus => e.F z)
  immersion : ∀ z ∈ standardAnnulus, Function.Injective (fderiv ℝ e.F z)

variable {g : E3 → Bil3} {k : ℕ} {S : ℝ} {e : ShellChart}

theorem regularShell_of_jets (h : ExtendedJets g k S e) : RegularShell e := by
  have hs : standardAnnulus ⊆ e.F.source := h.2.symm ▸ standardAnnulus_subset
  refine ⟨h.2,h.1.1.forward,h.1.1.inverse,?_,?_⟩
  · let : CompactSpace standardAnnulus := isCompact_iff_compactSpace.mp standardAnnulus_compact
    have hc := (e.F.continuousOn.mono hs).domRestrict
    exact hc.isClosedEmbedding (fun x y he => Subtype.ext (e.F.injOn (hs x.property)
      (hs y.property) he))
  intro z hz
  exact (regular_of_close (h.1.1.forward _ (hs hz)) (by
    have hh := (h.1.2 0 (Nat.zero_le _) z hz).trans (chartError_le k)
    simpa using hh)).2

theorem RegularShell.domain (h : RegularShell e) : standardAnnulus ⊆ e.F.source := by
  rw [h.source]
  exact standardAnnulus_subset

theorem RegularShell.mem (h : RegularShell e) {x : E3} :
    x ∈ e.F '' standardAnnulus ↔ x ∈ e.F.target ∧ e.F.symm x ∈ standardAnnulus := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨e.F.map_source (h.domain hu),by rwa [e.F.left_inv (h.domain hu)]⟩
  rintro ⟨hx,hu⟩
  exact ⟨_,hu,e.F.right_inv hx⟩

theorem RegularShell.covers (h : RegularShell e) {r : E3 → ℝ} {ε : ℝ}
    (hh : e.Radial r S ε) (hs : ε ≤ 1/1000) {x : E3} (hx : x ∈ e.F.target)
    (hl : 1/4 ≤ r x / S) (hu : r x / S ≤ 4) : x ∈ e.F '' standardAnnulus := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((hh x hx).trans hs)
  exact h.mem.mpr ⟨hx,by constructor <;> linarith⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable {Φ : E3 ≃ₜ X} {o : X}

/-- Uniform convergence on the full closed annulus, with all metric derivatives. -/
structure SmoothAnnularLimit (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3)
    (S : ℕ → ℝ) (e : ℕ → ShellChart) : Prop where
  smooth : ∀ n, RegularShell (e n)
  radius : TendstoUniformlyOn
    (fun n z => dist (Φ ((e n).F z)) o / S n) (fun z => ‖z‖) atTop standardAnnulus
  derivatives : ∀ m : ℕ, TendstoUniformlyOn
    (fun n => iteratedFDeriv ℝ m (scaledPullback g (S n) (e n).F - fun _ => flatMetric))
    (fun _ => 0) atTop standardAnnulus

theorem tendsto_chartError : Tendsto chartError atTop (𝓝 0) := by
  unfold chartError
  simpa only [zero_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (1000:ℝ)

omit [MeasurableSpace X] in
theorem smooth_limit {S : ℕ → ℝ} {e : ℕ → ShellChart} {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (hs : ∀ n, RegularShell (e n))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, (e n).Radial (fun x => dist (Φ x) o) (S n) (δ n))
    (hj : ∀ᶠ n in atTop, ExtendedJets g (k n) (S n) (e n)) :
    SmoothAnnularLimit Φ o g S e := by
  have hm := tendsto_chartError.comp hk
  refine ⟨hs,Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_),fun m =>
    Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)⟩
  · filter_upwards [hδ.eventually (gt_mem_nhds hε),hr] with n hn hr' z hz
    have hu := (hs n).domain hz
    have hb := hr' _ ((e n).F.map_source hu)
    rw [(e n).F.left_inv hu] at hb
    rw [Real.dist_eq]
    exact hb.trans_lt hn
  filter_upwards [hm.eventually (gt_mem_nhds hε),hk.eventually (eventually_ge_atTop m),hj]
    with n hn hmn hj' z hz
  rw [dist_zero_left]
  exact (hj'.1.2 _ hmn _ hz).trans_lt hn

end Blowdown

end StationaryEnds.RiemannianAppendix
