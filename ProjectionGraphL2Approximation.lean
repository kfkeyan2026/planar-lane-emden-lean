import ProjectionEuclideanGraphTransport
import ProjectionWeakSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

theorem bounded_multiplier_memLp {μ : Measure EuclideanPlane}
    {c g : EuclideanPlane → ℝ} {K : ℝ}
    (hc : AEStronglyMeasurable c μ) (hbound : ∀ᵐ x ∂μ, |c x| ≤ K)
    (hg : MemLp g 2 μ) : MemLp (fun x => c x*g x) 2 μ := by
  apply MemLp.of_le_mul (c := K) hg (hc.mul hg.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  simpa only [Pi.mul_apply,norm_mul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))

theorem bounded_multiplier_eLpNorm_tendsto {μ : Measure EuclideanPlane}
    {c : EuclideanPlane → ℝ} {g : ℕ → EuclideanPlane → ℝ} {K : ℝ}
    (hbound : ∀ᵐ x ∂μ, |c x| ≤ K)
    (hg : Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => c x*g n x) 2 μ) atTop (𝓝 0) := by
  have htop : Tendsto (fun n => ENNReal.ofReal K*eLpNorm (g n) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ => bot_le)
  intro n
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards [hbound] with x hx
  simpa only [norm_mul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg (g n x))

theorem eLpNorm_add_tendsto_zero {μ : Measure EuclideanPlane}
    {f g : ℕ → EuclideanPlane → ℝ}
    (hfmeas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hgmeas : ∀ n, AEStronglyMeasurable (g n) μ)
    (hf : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x+g n x) 2 μ) atTop (𝓝 0) := by
  have htop : Tendsto (fun n => eLpNorm (f n) 2 μ+eLpNorm (g n) 2 μ) atTop (𝓝 0) := by
    simpa only [add_zero] using hf.add hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ => bot_le)
  intro n
  exact eLpNorm_add_le (hfmeas n) (hgmeas n) (by norm_num : (1 : ENNReal) ≤ 2)

end RadialPower.ProjectionBoundaryGeometry
