import ProjectionLogBoundaryDatum
import ProjectionClassicalGreenRegularPart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionSpatial
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A fixed cutoff, independent of the moving pole, lifts every nearby
logarithmic boundary datum. The zero cutoff resolves the moving singularity. -/
def localLogLifting (ξ₀ : V) (d : ℝ) (hd : 0 < d) (z : V × V) : ℝ :=
  exteriorCutoff ξ₀ d hd z.2 * (-Real.log ‖z.2-z.1‖/(2*Real.pi))

/-- Genuine joint smoothness in pole and spatial variables, including where
these variables coincide, follows from the actual cutoff vanishing there. -/
theorem localLogLifting_contDiffAt (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    {z : V × V} (hz : z.1 ∈ ball ξ₀ (d/8)) (n : ℕ∞) :
    ContDiffAt ℝ n (localLogLifting ξ₀ d hd) z := by
  by_cases he : z.2=z.1
  · have hx : z.2 ∈ ball ξ₀ (centreBump ξ₀ d hd).rIn := by
      change dist z.2 ξ₀ < d/4
      rw [he]
      have ht := mem_ball.mp hz
      linarith
    have hone := ((centreBump ξ₀ d hd).eventuallyEq_one_of_mem_ball hx).comp_tendsto
      (continuous_snd.tendsto z)
    apply (contDiffAt_const : ContDiffAt ℝ n (fun _ : V × V => (0 : ℝ)) z).congr_of_eventuallyEq
    filter_upwards [hone] with y hy
    change centreBump ξ₀ d hd y.2=1 at hy
    simp [localLogLifting,exteriorCutoff,hy]
  · have hb : ContDiffAt ℝ n (fun y : V × V => exteriorCutoff ξ₀ d hd y.2) z :=
      contDiffAt_const.sub ((centreBump ξ₀ d hd).contDiffAt.comp z contDiffAt_snd)
    have hn : ContDiffAt ℝ n (fun y : V × V => ‖y.2-y.1‖) z :=
      (contDiffAt_norm ℝ (sub_ne_zero.mpr he)).comp z (contDiffAt_snd.sub contDiffAt_fst)
    exact hb.mul ((hn.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))).neg.div_const _)

theorem localLogLifting_contDiffOn (ξ₀ : V) {d : ℝ} (hd : 0 < d) (n : ℕ∞) :
    ContDiffOn ℝ n (localLogLifting ξ₀ d hd) (ball ξ₀ (d/8) ×ˢ univ) :=
  fun _ hz => (localLogLifting_contDiffAt ξ₀ hd hz.1 n).contDiffWithinAt

/-- Every nearby pole supplies actual globally smooth lifting data. -/
theorem localLogLifting_slice_contDiff (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    {ξ : V} (hξ : ξ ∈ ball ξ₀ (d/8)) (n : ℕ∞) :
    ContDiff ℝ n (fun x => localLogLifting ξ₀ d hd (ξ,x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (localLogLifting_contDiffAt ξ₀ hd (z := (ξ,x)) hξ n).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The same fixed cutoff equals one on the true original boundary. -/
theorem localLogLifting_boundary {Ω : Set V} (hΩ : IsOpen Ω)
    {ξ₀ : V} {d : ℝ} (hd : 0 < d) (hball : ball ξ₀ d ⊆ Ω) (ξ : V) :
    EqOn (fun x => localLogLifting ξ₀ d hd (ξ,x))
      (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) := by
  intro x hx
  have he := exterior_product_eq_on_boundary hΩ hd hball
    (fun y => -Real.log ‖y-ξ‖/(2*Real.pi)) hx
  simpa only [localLogLifting,one_div,Real.log_inv] using he

end RadialPower.MatchingGreen
