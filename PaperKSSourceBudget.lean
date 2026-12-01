import PaperClassicalH01
import PaperGreenEuler

/-! Uniform weighted source bounds without a prior energy estimate.
A single actual solution with exponents (2,2) supplies the two positive
test weights. This is a preparatory step for the comparable-exponent peak bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace PlanarPDE
open PlanarPDE.EnergyGrowth
open RadialPower.ProjectionWeak
open scoped Topology
namespace PlanarArxiv.KS
local notation "Plane" => PlanarPDE.Plane

theorem poisson_reciprocal {Ω : Set Plane} {f g u v : Plane → ℝ}
    (hu : IsH01Poisson Ω f u) (hv : IsH01Poisson Ω g v) :
    (∫ x in Ω, f x*v x) = ∫ x in Ω, g x*u x := by
  let wu := DeGiorgi.MemW1p.someWitness hu.1.1
  let wv := DeGiorgi.MemW1p.someWitness hv.1.1
  rw [←(hu.2 wu v hv.1 wv).2,←(hv.2 wv u hu.1 wu).2]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => real_inner_comm _ _)

private theorem power_quadratic_budget {t r C : ℝ}
    (ht : 0 ≤ t) (hr : 2 ≤ r) (hC : 1 ≤ C) :
    2*C*t ≤ t^r+2*C^2 := by
  by_cases ht1 : 1 ≤ t
  · have hp : t^2 ≤ t^r := by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le ht1 hr
    nlinarith [sq_nonneg (t-C),sq_nonneg C]
  · have htn : t ≤ 1 := (lt_of_not_ge ht1).le
    nlinarith [Real.rpow_nonneg ht r,mul_nonneg (by linarith : 0 ≤ C) (sub_nonneg.mpr htn)]

private theorem closed_integrable (D : Domain) {f : Plane → ℝ}
    (hf : ContinuousOn f (closure D.region)) : IntegrableOn f D.region :=
  (hf.integrableOn_compact D.compact).mono_set subset_closure

theorem weighted_power_budget (D : Domain) {w φ : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hφ : ContinuousOn φ (closure D.region))
    (hw0 : ∀ x ∈ D.region, 0 ≤ w x) (hφ0 : ∀ x ∈ D.region, 0 ≤ φ x)
    {r C : ℝ} (hr : 2 ≤ r) (hC : 1 ≤ C) :
    2*C*(∫ x in D.region,w x*φ x) ≤
      (∫ x in D.region,(w x)^r*φ x)+2*C^2*(∫ x in D.region,φ x) := by
  have hwr := hw.rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ r))
  have hi := integral_mono_ae
    (closed_integrable D ((hw.mul hφ).const_mul (2*C)))
    (closed_integrable D ((hwr.mul hφ).add (hφ.const_mul (2*C^2))))
    (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      have h := mul_le_mul_of_nonneg_right (power_quadratic_budget (hw0 x hx) hr hC) (hφ0 x hx)
      dsimp only [Pi.mul_apply,Pi.add_apply]
      nlinarith)
  change (∫ x in D.region,2*C*(w x*φ x)) ≤
    ∫ x in D.region,(w x)^r*φ x+2*C^2*φ x at hi
  have hsplit : (∫ x in D.region,(w x)^r*φ x+2*C^2*φ x) =
      (∫ x in D.region,(w x)^r*φ x)+(∫ x in D.region,2*C^2*φ x) :=
    integral_add (closed_integrable D (hwr.mul hφ))
      (closed_integrable D (hφ.const_mul (2*C^2)))
  rw [hsplit,integral_const_mul,integral_const_mul] at hi
  exact hi

/-- A fixed genuine positive solution at (2,2) gives a uniform bound on
both weighted nonlinear sources for all p,q≥2. No energy bound is assumed. -/
theorem fixed_test_source_budget (D : Domain) (T : Solution D 2 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ Z : Solution D p q,
      (∫ x in D.region,(Z.v x)^p*T.v x) ≤ B ∧
      (∫ x in D.region,(Z.u x)^q*T.u x) ≤ B := by
  let C := max 1 (max (peak D T.u) (peak D T.v))
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  let mu := ∫ x in D.region,T.u x
  let mv := ∫ x in D.region,T.v x
  have hmu : 0 ≤ mu := integral_nonneg_of_ae
    (by filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx; exact (T.positive_u x hx).le)
  have hmv : 0 ≤ mv := integral_nonneg_of_ae
    (by filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx; exact (T.positive_v x hx).le)
  refine ⟨2*C^2*(mu+mv)+1,by positivity,?_⟩
  intro p q hp hq Z
  let A := ∫ x in D.region,Z.u x*T.u x
  let B := ∫ x in D.region,Z.v x*T.v x
  have hZ := ClassicalH01.solution_isH01Poisson D (by linarith : 0<p) (by linarith : 0<q) Z
  have hT := ClassicalH01.solution_isH01Poisson D (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<2) T
  have hV : (∫ x in D.region,(Z.v x)^p*T.v x) ≤ C*A := by
    rw [poisson_reciprocal hZ.1 hT.2]
    have hh := integral_mono_ae
      (closed_integrable D ((T.continuous_u.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ)≤2))).mul Z.continuous_u))
      (closed_integrable D ((Z.continuous_u.mul T.continuous_u).const_mul C))
      (by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
        have hb : T.u x ≤ C := (le_peak D T.continuous_u (subset_closure hx)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
        have hu := T.positive_u x hx
        have hz := Z.positive_u x hx
        dsimp only [Pi.mul_apply]
        rw [Real.rpow_two]
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hu.le hz.le)])
    simpa only [Pi.mul_apply,integral_const_mul,A] using hh
  have hU : (∫ x in D.region,(Z.u x)^q*T.u x) ≤ C*B := by
    rw [poisson_reciprocal hZ.2 hT.1]
    have hh := integral_mono_ae
      (closed_integrable D ((T.continuous_v.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ)≤2))).mul Z.continuous_v))
      (closed_integrable D ((Z.continuous_v.mul T.continuous_v).const_mul C))
      (by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
        have hb : T.v x ≤ C := (le_peak D T.continuous_v (subset_closure hx)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
        have hv := T.positive_v x hx
        have hz := Z.positive_v x hx
        dsimp only [Pi.mul_apply]
        rw [Real.rpow_two]
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hv.le hz.le)])
    simpa only [Pi.mul_apply,integral_const_mul,B] using hh
  have hA := weighted_power_budget D Z.continuous_u T.continuous_u
    (fun x hx => (Z.positive_u x hx).le) (fun x hx => (T.positive_u x hx).le) hq hC
  have hB := weighted_power_budget D Z.continuous_v T.continuous_v
    (fun x hx => (Z.positive_v x hx).le) (fun x hx => (T.positive_v x hx).le) hp hC
  have ha : 0 ≤ A := integral_nonneg_of_ae
    (by filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx; exact mul_nonneg (Z.positive_u x hx).le (T.positive_u x hx).le)
  have hb : 0 ≤ B := integral_nonneg_of_ae
    (by filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx; exact mul_nonneg (Z.positive_v x hx).le (T.positive_v x hx).le)
  change 2*C*A ≤ _+2*C^2*mu at hA
  change 2*C*B ≤ _+2*C^2*mv at hB
  have hs : C*(A+B) ≤ 2*C^2*(mu+mv) := by nlinarith
  constructor <;> nlinarith [mul_nonneg hC0.le ha,mul_nonneg hC0.le hb]

end PlanarArxiv.KS
