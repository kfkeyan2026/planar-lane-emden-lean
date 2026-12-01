import ProjectionLogBoundaryDatum
import ProjectionExteriorCutoffJets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionSpatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem logBoundaryDatum_translation (ξ : E) {d : ℝ} (hd : 0 < d) (x : E) :
    logBoundaryDatum ξ d hd x = logBoundaryDatum (0 : E) d hd (x-ξ) := by
  simp only [logBoundaryDatum,exteriorCutoff_translation ξ d hd x,sub_zero]

theorem logBoundaryDatum_translation_fun (ξ : E) {d : ℝ} (hd : 0 < d) :
    logBoundaryDatum ξ d hd = fun x => logBoundaryDatum (0 : E) d hd (x-ξ) :=
  funext (logBoundaryDatum_translation ξ hd)

theorem logBoundaryDatum_spatial_derivative (ξ x : E) {d : ℝ} (hd : 0 < d) :
    fderiv ℝ (logBoundaryDatum ξ d hd) x =
      fderiv ℝ (logBoundaryDatum (0 : E) d hd) (x-ξ) := by
  rw [logBoundaryDatum_translation_fun ξ hd,fderiv_comp_sub]

theorem logBoundaryDatum_joint_contDiff {d : ℝ} (hd : 0 < d) (n : ℕ∞) :
    ContDiff ℝ n (fun z : E × E => logBoundaryDatum z.2 d hd z.1) := by
  have he : (fun z : E × E => logBoundaryDatum z.2 d hd z.1) =
      fun z : E × E => logBoundaryDatum (0 : E) d hd (z.1-z.2) :=
    funext fun z => logBoundaryDatum_translation z.2 hd z.1
  rw [he]
  exact (logBoundaryDatum_contDiff (0 : E) hd n).comp (contDiff_fst.sub contDiff_snd)

theorem logBoundaryDatum_spatial_derivative_joint_continuous {d : ℝ} (hd : 0 < d) :
    Continuous (fun z : E × E => fderiv ℝ (logBoundaryDatum z.2 d hd) z.1) := by
  have he : (fun z : E × E => fderiv ℝ (logBoundaryDatum z.2 d hd) z.1) =
      fun z : E × E => fderiv ℝ (logBoundaryDatum (0 : E) d hd) (z.1-z.2) :=
    funext fun z => logBoundaryDatum_spatial_derivative z.2 z.1 hd
  rw [he]
  exact ((logBoundaryDatum_contDiff (0 : E) hd 1).continuous_fderiv (by norm_num)).comp
    (continuous_fst.sub continuous_snd)

/-- A compact set of actual interior poles supplies one smooth logarithmic
lifting family and one radius, valid for every pole and every boundary point. -/
theorem compact_poles_common_log_lifting {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ d : ℝ, ∃ hd : 0 < d,
      (∀ ξ ∈ K, closedBall ξ d ⊆ Ω) ∧
      (∀ ξ ∈ K, ContDiff ℝ 4 (logBoundaryDatum ξ d hd)) ∧
      (∀ ξ ∈ K, EqOn (logBoundaryDatum ξ d hd)
        (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω)) ∧
      Continuous (fun z : E × E => logBoundaryDatum z.2 d hd z.1) ∧
      Continuous (fun z : E × E => fderiv ℝ (logBoundaryDatum z.2 d hd) z.1) := by
  obtain ⟨d,hd,hs⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hb (ξ : E) (hξ : ξ ∈ K) : closedBall ξ d ⊆ Ω :=
    (closedBall_subset_cthickening hξ d).trans hs
  exact ⟨d,hd,hb,fun ξ _ => logBoundaryDatum_contDiff ξ hd 4,
    fun ξ hξ => logBoundaryDatum_eq_on_boundary hΩ hd (ball_subset_closedBall.trans (hb ξ hξ)),
    (logBoundaryDatum_joint_contDiff hd 1).continuous,
    logBoundaryDatum_spatial_derivative_joint_continuous hd⟩

end RadialPower.SignedGreen
