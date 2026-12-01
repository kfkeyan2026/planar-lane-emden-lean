import PaperPowerBallLimit
import ReversePohozaevIntegral
import EnergyNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open RadialPower.ReducedEquations
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

theorem bounded_real_factor_mul_zero {a f : ℕ → ℝ} {B : ℝ}
    (hb : ∀ n, |a n| ≤ B) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => a n*f n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => B*|f n|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hf.abs.const_mul B
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
  simpa only [Real.norm_eq_abs,abs_mul] using
    mul_le_mul_of_nonneg_right (hb n) (abs_nonneg (f n))

theorem harmonic_coefficient_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    |P p q/(p+1)| ≤ 2 ∧ |P p q/(q+1)| ≤ 2 := by
  have hP : 0 < P p q := by unfold P; positivity
  have hs : 0 < p+q := add_pos hp hq
  have h1 : 0 < p+1 := by linarith
  have h2 : 0 < q+1 := by linarith
  have hpp : P p q ≤ 2*p := by
    unfold P
    apply (div_le_iff₀ hs).mpr
    nlinarith [sq_nonneg p]
  have hpq : P p q ≤ 2*q := by
    unfold P
    apply (div_le_iff₀ hs).mpr
    nlinarith [sq_nonneg q]
  rw [abs_of_pos (div_pos hP h1),abs_of_pos (div_pos hP h2)]
  exact ⟨(div_le_iff₀ h1).mpr (by linarith),(div_le_iff₀ h2).mpr (by linarith)⟩

/-- The two coefficients may oscillate separately. Their sum tends to two,
which suffices when the two energy masses have the same limit. -/
theorem paired_harmonic_mass_limit (p q U V : ℕ → ℝ) {θ : ℝ}
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (hU : Tendsto U atTop (𝓝 θ)) (hV : Tendsto V atTop (𝓝 θ)) :
    Tendsto (fun n => P (p n) (q n)/(q n+1)*U n+
      P (p n) (q n)/(p n+1)*V n) atTop (𝓝 (2*θ)) := by
  have hu := bounded_real_factor_mul_zero
    (fun n => (harmonic_coefficient_bound (hp n) (hq n)).2)
    (by simpa only [sub_self] using hU.sub_const θ)
  have hv := bounded_real_factor_mul_zero
    (fun n => (harmonic_coefficient_bound (hp n) (hq n)).1)
    (by simpa only [sub_self] using hV.sub_const θ)
  have ht : Tendsto (fun n => (P (p n) (q n)/(q n+1)+
      P (p n) (q n)/(p n+1))*θ) atTop (𝓝 (2*θ)) := by
    convert (PlanarEnergy.harmonic_times_sigma_tendsto_two p q hpt hqt).mul_const θ using 1
    funext n
    unfold P PlanarEnergy.P PlanarEnergy.sigma
    ring
  have hall := (hu.add hv).add ht
  simp only [zero_add] at hall
  convert hall using 1
  funext n
  ring

theorem solution_nonlinearEnergy_integral (D : Domain) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (Z : Solution D p q)
    {a : E} {r : ℝ} (hball : closedBall a r ⊆ D.region) :
    (∫ x in closedBall a r, nonlinearEnergy p q Z.u Z.v x)=
      (∫ x in closedBall a r, Z.u x^(q+1))/(q+1)+
      (∫ x in closedBall a r, Z.v x^(p+1))/(p+1) := by
  have hu : IntegrableOn (fun x => Z.u x^(q+1)) (closedBall a r) volume := ((Z.continuous_u.rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ q+1))).mono
    (hball.trans subset_closure)).integrableOn_compact (isCompact_closedBall a r)
  have hv : IntegrableOn (fun x => Z.v x^(p+1)) (closedBall a r) volume := ((Z.continuous_v.rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ p+1))).mono
    (hball.trans subset_closure)).integrableOn_compact (isCompact_closedBall a r)
  calc
    _ = ∫ x in closedBall a r, Z.u x^(q+1)/(q+1)+Z.v x^(p+1)/(p+1) := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      simp only [nonlinearEnergy,max_eq_left ((Z.positive_u x (hball hx)).le),
        max_eq_left ((Z.positive_v x (hball hx)).le)]
    _ = _ := by rw [integral_add (hu.div_const _) (hv.div_const _),integral_div,integral_div]

theorem solution_pohozaev_bulk_limit (D : Domain) (p q : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n)) {a : E} {r θ : ℝ}
    (hball : closedBall a r ⊆ D.region)
    (hU : Tendsto (fun n => P (p n) (q n)*(∫ x in closedBall a r, (Z n).u x^(q n+1)))
      atTop (𝓝 θ))
    (hV : Tendsto (fun n => P (p n) (q n)*(∫ x in closedBall a r, (Z n).v x^(p n+1)))
      atTop (𝓝 θ)) :
    Tendsto (fun n => 2*P (p n) (q n)^2*
      (∫ x in closedBall a r, nonlinearEnergy (p n) (q n) (Z n).u (Z n).v x))
      atTop (𝓝 (4*θ)) := by
  have h := (paired_harmonic_mass_limit p q _ _ hp hq hpt hqt hU hV).const_mul 2
  convert h using 1
  · funext n
    rw [solution_nonlinearEnergy_integral D (hp n) (hq n) (Z n) hball]
    ring
  · ring

end PlanarArxiv.Concentration
