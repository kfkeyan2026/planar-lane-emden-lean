import TransportTestingDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Matching
open ReducedEquations ProjectedLinear Residual RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Weighted and integral bounds for the actual derivative under simultaneous
translation. All conditional-sup and integrability prerequisites are derived.
Identifying this translation with the original cutoff vector field is a
separate geometric step. -/
theorem translated_testing_weight_estimates {n : ℕ}
    {L : (Fin n → E) → ℝ} {L' : (Fin n → E) →L[ℝ] ℝ} {ξ : Fin n → E}
    (hL : HasFDerivAt L L' ξ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {B C σ : ℝ} (hB : ∀ r, |χ r| ≤ B) (hC : ‖L'‖ ≤ C) (hσ : σ ≤ 2)
    (δ : Fin n → ℝ) (hδ : ∀ j, 0 < δ j) (i : Fin n) (j : Fin 2)
    (hscale : δ i = Real.exp (-L ξ)) (v : Fin n → E) (hv : ‖v‖ ≤ 1)
    (Ω : Set E) :
    ∃ Qdot : E → ℝ, Continuous Qdot ∧
      (∀ x : E, HasDerivAt (fun t : ℝ => translationTestingWeight χ
        (Real.exp (-L (ξ+t • v))) ((ξ+t • v) i) j (x+t • v i)) (Qdot x) 0) ∧
      Integrable Qdot ∧ starGauge Ω (residualWeight σ δ ξ) Qdot ≤ 2304*B*C ∧
      (∫ x in Ω, |Qdot x|) ≤ (9*B*C)*(∫ y : E, Real.exp (equalProfile ‖y‖)) := by
  let a : ℝ := L' v
  let Qdot : E → ℝ := fun x => a*scaledTestingDilation χ (δ i) (ξ i) j x
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have ha : |a| ≤ C := by
    have hh := L'.le_opNorm v
    change |a| ≤ ‖L'‖*‖v‖ at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hC)
  obtain ⟨hint,hintBound⟩ := scaledTestingDilation_integrable_bound hχ hB (hδ i) (ξ i) j
  refine ⟨Qdot,(scaledTestingDilation_continuous hχ (δ i) (ξ i) j).const_mul a,?_,
    hint.const_mul a,?_,?_⟩
  · intro x
    simpa only [Qdot, a, hscale] using translated_testing_weight_hasDerivAt hL χ i j v x
  · apply (starGauge_bound (by positivity : 0 ≤ 2304*B*C) ?_).2
    intro x _hx
    apply (div_le_iff₀ (zero_lt_one.trans_le (residualWeight_bounds σ δ ξ hδ x).1)).2
    change |a*scaledTestingDilation χ (δ i) (ξ i) j x| ≤ _
    rw [abs_mul]
    calc
      _ ≤ C*(2304*B*scaledBubbleWeight σ (δ i) (ξ i) x) :=
        mul_le_mul ha (scaledTestingDilation_weight_bound hB hσ (hδ i) (ξ i) x j)
          (abs_nonneg _) hC0
      _ ≤ C*(2304*B*residualWeight σ δ ξ x) := by
        gcongr
        exact (residualWeight_bounds σ δ ξ hδ x).2 i
      _ = _ := by ring
  · have hI : 0 ≤ ∫ y : E, Real.exp (equalProfile ‖y‖) :=
      integral_nonneg (fun _ => (Real.exp_pos _).le)
    change (∫ x in Ω, |a*scaledTestingDilation χ (δ i) (ξ i) j x|) ≤ _
    simp_rw [abs_mul]
    rw [integral_const_mul]
    calc
      _ ≤ |a| * ((9*B)*(∫ y : E, Real.exp (equalProfile ‖y‖))) :=
        mul_le_mul_of_nonneg_left (hintBound Ω) (abs_nonneg a)
      _ ≤ C*((9*B)*(∫ y : E, Real.exp (equalProfile ‖y‖))) := by gcongr
      _ = _ := by ring

end RadialPower.Matching
