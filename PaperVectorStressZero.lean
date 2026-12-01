import PaperVectorCircleLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open RadialPower.ProjectedLinear RadialPower.ReducedEquations
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

theorem circleEnergyFlux_tendsto_zero_of_uniform
    {a : E} {r : ℝ} (hr : 0 < r) (F : ℕ → E → ℝ)
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ,
      |F n (physicalCircle a r θ)| < ε) :
    Tendsto (fun n => circleEnergyFlux a r (F n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hC : 0 < 2*Real.pi*r+1 := by positivity
  filter_upwards [hF (ε/(2*Real.pi*r+1)) (div_pos hε hC)] with n hn
  rw [dist_zero_right]
  have hh := circleEnergyFlux_norm_le hr.le (F := F n) (fun θ => by
    rw [←physicalCircle_eq_circle]
    exact (hn θ).le)
  apply lt_of_le_of_lt hh
  have hpos := div_pos hε hC
  have he := (div_mul_cancel₀ ε (ne_of_gt hC))
  nlinarith

/-- Rescaling the original translation identity uses two powers of the
scale in both the stress and the original nonlinear energy. -/
theorem solution_scaled_vector_stress_identity (D : Domain) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (Z : Solution D p q) (s : ℝ)
    {a : E} {r : ℝ} (hr : 0 < r) (hball : closedBall a r ⊆ D.region) :
    circleStressFlux a r (DeGiorgi.smoothGradField (fun x => s*Z.u x))
      (DeGiorgi.smoothGradField (fun x => s*Z.v x)) =
      -circleEnergyFlux a r (fun x => s^2*nonlinearEnergy p q Z.u Z.v x) := by
  have hzero := solution_vector_pohozaev_zero D hp hq Z hr hball
  have hsplit := nonlinearForce_split hp hq hr.le
    (fun x hx => (Z.smooth_u x (hball hx)).of_le (by norm_num))
    (fun x hx => (Z.smooth_v x (hball hx)).of_le (by norm_num))
  change nonlinearForce p q Z.u Z.v a r =
    circleStressFlux a r (DeGiorgi.smoothGradField Z.u) (DeGiorgi.smoothGradField Z.v)+
      circleEnergyFlux a r (nonlinearEnergy p q Z.u Z.v) at hsplit
  have hraw : circleStressFlux a r (DeGiorgi.smoothGradField Z.u)
      (DeGiorgi.smoothGradField Z.v) = -circleEnergyFlux a r (nonlinearEnergy p q Z.u Z.v) := by
    exact eq_neg_of_add_eq_zero_left (hsplit.symm.trans hzero)
  have he : circleEnergyFlux a r (fun x => s^2*nonlinearEnergy p q Z.u Z.v x) =
      s^2 • circleEnergyFlux a r (nonlinearEnergy p q Z.u Z.v) := by
    unfold circleEnergyFlux
    simp_rw [mul_smul]
    rw [intervalIntegral.integral_smul,smul_smul,smul_smul,mul_comm r]
  rw [DeGiorgi.smoothGradField_smul,DeGiorgi.smoothGradField_smul,
    circleStressFlux_smul,hraw,smul_neg,he]
  congr 2
  ring

theorem solution_scaled_circleStress_tendsto_zero (D : Domain)
    (p q s : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (Z : ∀ n, Solution D (p n) (q n))
    {a : E} {r : ℝ} (hr : 0 < r) (hball : closedBall a r ⊆ D.region)
    (he : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ,
      |s n^2*nonlinearEnergy (p n) (q n) (Z n).u (Z n).v (physicalCircle a r θ)| < ε) :
    Tendsto (fun n => circleStressFlux a r
      (DeGiorgi.smoothGradField (fun x => s n*(Z n).u x))
      (DeGiorgi.smoothGradField (fun x => s n*(Z n).v x))) atTop (𝓝 0) := by
  have hh := (circleEnergyFlux_tendsto_zero_of_uniform hr
    (fun n x => s n^2*nonlinearEnergy (p n) (q n) (Z n).u (Z n).v x) he).neg
  simpa only [neg_zero,←solution_scaled_vector_stress_identity D (hp _) (hq _) (Z _) _ hr hball] using hh

end PlanarArxiv.Concentration
