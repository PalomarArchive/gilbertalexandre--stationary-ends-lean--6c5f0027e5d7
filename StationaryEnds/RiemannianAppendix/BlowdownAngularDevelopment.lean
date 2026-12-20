module

public import StationaryEnds.RiemannianAppendix.BlowdownRegular
public import StationaryEnds.RiemannianAppendix.BlowdownRoundAtlas

/-!
# Smooth angular development through the poles

Identify the initial meridian directions in the limiting atlas with
those of the round atlas via a linear change of basis. This yields smooth
coordinates through the poles without an assumed smooth development.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {Y : Type*} [MetricSpace Y] {K : Y → ℝ} {L : PolarLink Y K} {e : Y → Plane → Y}
  {x : E3}

def roundRay (z : Round) := Round.rays (S := fun _ => 1) (fun _ => one_pos) z

lemma round_transition (hx : x ∈ model) :
    CenteredTransition Round.link Round.normalDisk x := by
  obtain ⟨a,h₀,ha,hh⟩ := Round.development hx
  exact ⟨Round.angularPart ∘ a,by rw [Function.comp_apply,h₀,map_zero],
    ha.mono fun z hz => Round.angularPart.contDiff.contDiffAt.comp z hz,
    hh.mono fun _ hz => congrArg Prod.snd hz⟩

lemma fan_transfer {s : Bool} (A : Fan Round.link Round.normalDisk s)
    (B : Fan L e s) (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    (ha : CircleTrace A.u) (hb : CircleTrace B.u) :
    ∀ᶠ w in 𝓝 (0:Plane), ∀ z : E3, 0 < ‖z‖ →
      Round.link.point z = Round.normalDisk (endPoint Round.link s) w →
      L.point z = e (endPoint L s) (CircleTrace.changeBasis A.u B.u w) := by
  let y := endPoint Round.link s
  obtain ⟨d,hd,hi⟩ := (roundRay y).normal_injection
  change InjOn (Round.normalDisk y) (closedBall 0 d) at hi
  have h₀ : ∀ᶠ w in 𝓝 (0:Plane), dist (Round.normalDisk y w) y = ‖w‖ :=
    (roundRay y).link_distance
  filter_upwards [h₀,closedBall_mem_nhds (0:Plane) (lt_min hd (lt_min A.pos B.pos))]
    with w hw h
  rw [mem_closedBall,dist_zero_right,le_min_iff,le_min_iff] at h
  intro z hz he
  obtain ⟨θ,hθ,φ,hφ,hz'⟩ := spherical_representation z hz
  have hq := Round.minimizing.point_sph (fun _ => rfl) hz hθ hφ
  rw [← hz',he] at hq
  have ht := meridian_center Round.minimizing Round.arc (fun _ => rfl) s hφ hθ
  rw [← hq] at ht
  have hθ' : colatitude s ‖w‖ = θ := by
    rw [show ‖w‖ = colatitude s θ from hw.symm.trans ht,colatitude_inv]
  have ha' := A.eqn _ hφ _ ⟨norm_nonneg w,h.2.1⟩
  rw [hθ',← hq] at ha'
  have hh : w = ‖w‖ • A.u φ :=
    hi (mem_closedBall.mpr (by rw [dist_zero_right]; exact h.1))
      (mem_closedBall.mpr (by rw [dist_zero_right,norm_smul_of_nonneg (norm_nonneg _),
        ha.unit _ hφ,mul_one]; exact h.1)) ha'
  have hc := hm.point_sph hK hz hθ hφ
  rw [← hz'] at hc
  have hb' := B.eqn _ hφ _ ⟨norm_nonneg w,h.2.2⟩
  rw [hθ',← hc] at hb'
  rwa [hh,map_smul,CircleTrace.changeBasis_apply ha hb hφ]

lemma PolarAtlas.pole (h : PolarAtlas L e) (hm : L.Minimizing)
    (harc : L.ArcLength) (hK : ∀ y, K y = 1)
    (hin : ∀ y, ∃ r > 0, InjOn (e y) (closedBall (0:Plane) r))
    (hd : ∀ y, ∀ᶠ w in 𝓝 (0:Plane), dist (e y w) y = ‖w‖)
    (hx : x ∈ model) (s : Bool) (hr : Round.link.point x = endPoint Round.link s)
    (hy : L.point x = endPoint L s) : CenteredTransition L e x := by
  let A := Round.atlas.fan Round.minimizing Round.arc (fun _ => rfl) s
  let B := h.fan hm harc hK s
  let y := endPoint Round.link s
  have ha := A.trace Round.atlas Round.minimizing Round.arc (fun _ => rfl)
    (roundRay y).normal_injection (roundRay y).link_distance
  have hb := B.trace h hm harc hK (hin _) (hd _)
  obtain ⟨b,h₀,hs,hh⟩ := round_transition hx
  have hc : Tendsto b (𝓝 x) (𝓝 0) := h₀ ▸ hs.self_of_nhds.continuousAt.tendsto
  let C := CircleTrace.changeBasis A.u B.u
  refine ⟨C ∘ b,by rw [Function.comp_apply,h₀,map_zero],
    hs.mono fun z hz => C.contDiff.contDiffAt.comp z hz,?_⟩
  filter_upwards [model_open.mem_nhds hx,hh,hc.eventually (fan_transfer A B hm hK ha hb)]
    with z hz hu hv
  rw [hr] at hu
  rw [hy]
  exact hv z (band_pos hz) hu

theorem PolarAtlas.transition (h : PolarAtlas L e) (hm : L.Minimizing)
    (ha : L.ArcLength) (hK : ∀ y, K y = 1)
    (hin : ∀ y, ∃ r > 0, InjOn (e y) (closedBall (0:Plane) r))
    (hd : ∀ y, ∀ᶠ w in 𝓝 (0:Plane), dist (e y w) y = ‖w‖)
    (hx : x ∈ model) : CenteredTransition L e x := by
  have hp := band_pos hx
  obtain ⟨θ,hθ,φ,hφ,he⟩ := spherical_representation x hp
  by_cases hi : θ ∈ Ioo 0 π
  · exact he.symm ▸ h.regular hm hK hp hi φ
  obtain ⟨s,hs⟩ : ∃ s, θ = colatitude s 0 := by
    rcases hθ.1.eq_or_lt with h₁|h₁
    · exact ⟨false,h₁.symm⟩
    have hπ := hθ.2.eq_or_lt.resolve_right (fun h₂ => hi ⟨h₁,h₂⟩)
    exact ⟨true,by simpa [colatitude] using hπ⟩
  refine h.pole hm ha hK hin hd hx s ?_ ?_
  · rw [he,Round.minimizing.point_sph (fun _ => rfl) hp hθ hφ,hs]
    exact exp_endpoint Round.minimizing (fun _ => rfl) s hφ
  rw [he,hm.point_sph hK hp hθ hφ,hs]
  exact exp_endpoint hm hK s hφ

theorem PolarAtlas.development (h : PolarAtlas L e) (hm : L.Minimizing)
    (ha : L.ArcLength) (hK : ∀ y, K y = 1)
    (hin : ∀ y, ∃ r > 0, InjOn (e y) (closedBall (0:Plane) r))
    (hd : ∀ y, ∀ᶠ w in 𝓝 (0:Plane), dist (e y w) y = ‖w‖)
    (hx : x ∈ model) :
    ∃ a : E3 → E3, a x = 0 ∧ (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ a z) ∧
      ∀ᶠ z in 𝓝 x, (‖z‖,L.point z) = normalMap ‖x‖ (e (L.point x)) (a z) := by
  obtain ⟨b,h₀,hs,hh⟩ := h.transition hm ha hK hin hd hx
  let a (z : E3) := split.symm (‖z‖/‖x‖ - 1,b z)
  have hp := band_pos hx
  refine ⟨a,?_,?_,?_⟩
  · simp [a,div_self hp.ne',h₀]
  · filter_upwards [model_open.mem_nhds hx,hs] with z hz hb
    exact split.symm.contDiff.contDiffAt.comp z
      ((((contDiffAt_id.norm ℝ (norm_pos_iff.mp (band_pos hz))).div_const _).sub
        contDiffAt_const).prodMk hb)
  filter_upwards [hh] with z hz
  simp only [a,normalMap,ContinuousLinearEquiv.apply_symm_apply,hz]
  congr 1
  field_simp
  ring

end StationaryEnds.RiemannianAppendix.Blowdown
