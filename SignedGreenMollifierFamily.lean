import SignedGreenMollifierScale
import SignedGreenMollifierValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

def unitMollifierBump : ContDiffBump (0 : E) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

def scaledMollifierBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) :=
  ⟨ε/2, ε, by positivity, by linarith⟩

theorem scaledMollifierBump_apply {ε : ℝ} (hε : 0 < ε) (x : E) :
    scaledMollifierBump ε hε x = unitMollifierBump (ε⁻¹ • x) := by
  simp only [ContDiffBump.apply, scaledMollifierBump, unitMollifierBump,
    sub_zero, smul_smul]
  congr 1 <;> field_simp

theorem scaledMollifierBump_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ x : E, scaledMollifierBump ε hε x) =
      ε ^ 2 * (∫ x : E, unitMollifierBump x) := by
  simp_rw [scaledMollifierBump_apply hε]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume unitMollifierBump hε.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]

theorem scaledMollifierBump_normed {ε : ℝ} (hε : 0 < ε) :
    (scaledMollifierBump ε hε).normed volume =
      scaledKernel (unitMollifierBump.normed volume) ε := by
  ext x
  change (scaledMollifierBump ε hε x) / (∫ y : E, scaledMollifierBump ε hε y) =
    ε⁻¹^2 * (unitMollifierBump (ε⁻¹ • x) / (∫ y : E, unitMollifierBump y))
  rw [scaledMollifierBump_apply hε, scaledMollifierBump_integral hε]
  field_simp

theorem mollifier_value_error {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {ε H α : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) (hα : 0 ≤ α) (x : E)
    (hhold : ∀ y ∈ closedBall x ε, ∀ z ∈ closedBall x ε,
      ‖fderiv ℝ f y-fderiv ℝ f z‖ ≤ H*‖y-z‖^α) :
    |(∫ y : E, scaledKernel (unitMollifierBump.normed volume) ε y * f (x-y))-f x|
      ≤ H*ε^α*ε := by
  rw [← scaledMollifierBump_normed hε]
  exact normed_bump_holder_approx (scaledMollifierBump ε hε) hf hH hα hhold

theorem mollifier_jet_l1 (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      Integrable (fun x => ‖iteratedFDeriv ℝ n
        (scaledKernel (unitMollifierBump.normed volume) ε) x‖) volume ∧
      (∫ x : E, ‖iteratedFDeriv ℝ n
        (scaledKernel (unitMollifierBump.normed volume) ε) x‖) ≤ C*ε⁻¹^n := by
  let A := ∫ x : E, ‖iteratedFDeriv ℝ n (unitMollifierBump.normed volume) x‖
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨A+1, by linarith, fun ε hε => ⟨?_, ?_⟩⟩
  · exact scaledKernel_jet_integrable _ hε unitMollifierBump.contDiff_normed
      unitMollifierBump.hasCompactSupport_normed n
  · rw [scaledKernel_jet_l1 _ hε n]
    change ε⁻¹^n*A ≤ (A+1)*ε⁻¹^n
    nlinarith [pow_nonneg (inv_nonneg.mpr hε.le) n]

end RadialPower.SignedGreen
