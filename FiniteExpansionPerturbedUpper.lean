import RadialUniformLogTail
import RadialActualComplexWeights
import RadialPositiveFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem RegularEquation.log_perturbed_upper {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) {A m R η : ℝ}
    (hf : ∀ r > 0, f r ≤ 0) (hupper : ∀ r ≥ 0, w r ≤ A)
    (hm : 0 ≤ m) (hR : 1 ≤ R) (hflux : m ≤ -R*dw R)
    (hη : 0 ≤ η) (hηm : η ≤ m) :
    ∀ r ≥ 0, w r+η*radialLogWeight r ≤
      A+m*Real.log R+η*(1+Real.log 3) := by
  intro r hr
  have hRm : 0 ≤ m*Real.log R := mul_nonneg hm (Real.log_nonneg hR)
  by_cases hr1 : 1 ≤ r
  · have htail := eqn.log_upper_of_negative_flux hf hupper hm hR hflux hr1
    have hrpos : 0 < r := zero_lt_one.trans_le hr1
    have hlog : Real.log (2+r) ≤ Real.log 3+Real.log r := by
      rw [←Real.log_mul (by norm_num : (3:ℝ)≠0) hrpos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have hlog0 := Real.log_nonneg hr1
    have hmul := mul_le_mul_of_nonneg_left hlog hη
    have hmarg := mul_le_mul_of_nonneg_right hηm hlog0
    dsimp [radialLogWeight]
    linarith
  · have hlog : Real.log (2+r) ≤ Real.log 3 :=
      Real.log_le_log (by linarith) (by linarith [lt_of_not_ge hr1])
    have hmul := mul_le_mul_of_nonneg_left hlog hη
    have hup := hupper r hr
    dsimp [radialLogWeight]
    linarith

theorem Solution.small_global_weight_perturbations_bounded {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol) :
    ∃ η C : ℝ, 0 < η ∧ ∀ r ≥ 0,
      sol.u r+η*globalLogWeight sol.sourceMajorant r ≤ C ∧
      sol.v r+η*globalLogWeight sol.sourceMajorant r ≤ C := by
  obtain ⟨R,hR,hfu,hfv⟩ := sol.finite_mass_iff_fluxes.mp hs
  let T := max 1 R
  have hT : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hRT : R ≤ T := le_max_right _ _
  have hmu := sol.negative_equation_u.flux_monotone
    (fun r _ => (Real.exp_pos _).le) hR.le hT0 hRT
  have hmv := sol.negative_equation_v.flux_monotone
    (fun r _ => (Real.exp_pos _).le) hR.le hT0 hRT
  have hfluxU : (1:ℝ) ≤ -T*sol.du T := by
    rw [←sol.negative_equation_u.flux hR.le] at hfu
    nlinarith
  have hfluxV : (1:ℝ) ≤ -T*sol.dv T := by
    rw [←sol.negative_equation_v.flux hR.le] at hfv
    nlinarith
  let M := Real.exp (2*(∫ r in Ioi 0,radialSourceWeight r*radialLogWeight r*sol.sourceMajorant r))
  have hM : 0 < M := Real.exp_pos _
  let C := |s|+Real.log T+(1+Real.log 3)
  refine ⟨1/M,C,one_div_pos.mpr hM,?_⟩
  intro r hr
  have hW := (globalLogWeight_comparable (fun t _ => sol.sourceMajorant_nonneg t)
    (sol.sourceMajorant_integrable hs) hr).2
  change globalLogWeight sol.sourceMajorant r ≤ M*radialLogWeight r at hW
  have hW' : (1/M)*globalLogWeight sol.sourceMajorant r ≤ radialLogWeight r := by
    have hh := mul_le_mul_of_nonneg_left hW (one_div_pos.mpr hM).le
    simpa only [←mul_assoc,one_div_mul_cancel hM.ne',one_mul] using hh
  have hupperU (t : ℝ) (ht : 0 ≤ t) : sol.u t ≤ |s| :=
    (sol.decrease_and_tendsto.2.2.1 t ht).1.trans (le_abs_self s)
  have hupperV (t : ℝ) (ht : 0 ≤ t) : sol.v t ≤ |s| :=
    (sol.decrease_and_tendsto.2.2.1 t ht).2.trans (abs_nonneg s)
  have hu := sol.equation_u.log_perturbed_upper
    (fun t _ => neg_nonpos.mpr (Real.exp_pos _).le) hupperU
    (by norm_num : (0:ℝ)≤1) hT hfluxU (by norm_num : (0:ℝ)≤1) le_rfl r hr
  have hv := sol.equation_v.log_perturbed_upper
    (fun t _ => neg_nonpos.mpr (Real.exp_pos _).le) hupperV
    (by norm_num : (0:ℝ)≤1) hT hfluxV (by norm_num : (0:ℝ)≤1) le_rfl r hr
  dsimp [C]
  constructor <;> linarith

end RadialShooting

#print axioms RadialShooting.RegularEquation.log_perturbed_upper
#print axioms RadialShooting.Solution.small_global_weight_perturbations_bounded
