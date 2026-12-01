import NecessaryActualTightness
import NecessaryActualLogMoments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects.PositiveLocalSequence
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {D : PlanarPDE.Domain}

theorem source_core_integrals (s : PositiveLocalSequence D) (n : ℕ) :
    (∫ x in ball (0 : E) (s.radius n), sourceU s n x) =
      (∫ x in ball (0 : E) (s.radius n), s.f n x) ∧
    (∫ x in ball (0 : E) (s.radius n), sourceV s n x) =
      (∫ x in ball (0 : E) (s.radius n), s.g n x) :=
  ⟨setIntegral_congr_fun measurableSet_ball (fun _ hx => s.sourceU_eq n hx),
    setIntegral_congr_fun measurableSet_ball (fun _ hx => s.sourceV_eq n hx)⟩

theorem ordinary_tightness_log_moments (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K))
    (ht : s.OrdinaryTightness) :
    Tendsto (fun n => s.logMomentU n/s.logScale n) atTop (𝓝 0) ∧
    Tendsto (fun n => s.logMomentV n/s.logScale n) atTop (𝓝 0) := by
  have hlocal := s.actual_sources_locally_uniform hU hV hu hv 1
  obtain ⟨Cu,hCu,huc⟩ := (closed_ball_uniform_integrals
    (fun n => (s.truncated_sources_measurable n).1)
    (Real.continuous_exp.comp hV).continuousOn hlocal.1).1
  obtain ⟨Cv,hCv,hvc⟩ := (closed_ball_uniform_integrals
    (fun n => (s.truncated_sources_measurable n).2)
    (Real.continuous_exp.comp hU).continuousOn hlocal.2).1
  obtain ⟨_,_,hau,hav⟩ := s.actual_mass_limits_of_tightness hU hV hu hv ht
  obtain ⟨Mu,hMu⟩ := hau.isBoundedUnder_le
  obtain ⟨Mv,hMv⟩ := hav.isBoundedUnder_le
  let C := max Cu Cv
  let M := (2*Real.pi)*max 0 (max Mu Mv)
  have h2π : 0 < 2*Real.pi := by positivity
  apply s.actual_log_moments_vanish
    (C := C) (M := M) (hCu.trans (le_max_left _ _)) (by dsimp [M]; positivity)
  · filter_upwards [huc,hvc] with n hn hm
    intro x hx
    have hc := hn x (ball_subset_closedBall hx)
    have hd := hm x (ball_subset_closedBall hx)
    exact ⟨(le_abs_self _).trans (hc.trans (le_max_left _ _)),
      (le_abs_self _).trans (hd.trans (le_max_right _ _))⟩
  · filter_upwards [hMu,hMv] with n hn hm
    rw [(s.source_core_integrals n).1,(s.source_core_integrals n).2]
    have hfu : (∫ x in ball (0 : E) (s.radius n), s.f n x) ≤ Mu*(2*Real.pi) :=
      (div_le_iff₀ h2π).mp hn
    have hgv : (∫ x in ball (0 : E) (s.radius n), s.g n x) ≤ Mv*(2*Real.pi) :=
      (div_le_iff₀ h2π).mp hm
    have hMu' : Mu ≤ max 0 (max Mu Mv) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hMv' : Mv ≤ max 0 (max Mu Mv) :=
      (le_max_right _ _).trans (le_max_right _ _)
    constructor
    · exact hfu.trans (by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left hMu' h2π.le])
    · exact hgv.trans (by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left hMv' h2π.le])
  · intro ε hε
    obtain ⟨K,hK,he⟩ := s.ordinary_tightness_components ht ε hε
    refine ⟨K,hK,he.mono ?_⟩
    intro n hn
    have hmeas : MeasurableSet {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n} :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
    have hi : {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n} ⊆ ball (0 : E) (s.radius n) := by
      intro x hx
      simpa only [mem_ball,dist_zero_right] using hx.2
    have heu : (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, sourceU s n x) =
        (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, s.f n x) :=
      setIntegral_congr_fun hmeas (fun _ hx => s.sourceU_eq n (hi hx))
    have hev : (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, sourceV s n x) =
        (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, s.g n x) :=
      setIntegral_congr_fun hmeas (fun _ hx => s.sourceV_eq n (hi hx))
    rw [heu,hev,← (s.source_tail_integrals n K).1,← (s.source_tail_integrals n K).2]
    exact hn

end RadialPower.LocalDefects.PositiveLocalSequence
