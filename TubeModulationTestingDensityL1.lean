import TransportTestingDerivative
import ReducedTestingWeightDerivativeL1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Matching
open ReducedEquations ProjectedLinear RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The ordinary parameter density retains the spatial translation term.
The constant is chosen before the scale, coefficient and coordinate data. -/
theorem ordinary_testing_density_L1 {χ:ℝ→ℝ} {ρ:ℝ}
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχb:∀s,|χ s| ≤ 1) (hcut:∀s,2*ρ ≤ s → χ s=0) :
    ∃C:ℝ,0 < C ∧∀δ:ℝ,0 < δ → δ ≤ 1 →∀ξ:E,∀a:ℝ,∀h l:Fin 2,∀b:Bool,
      let Qdot:=fun x:E=>a*scaledTestingDilation χ δ ξ h x-
        (if b then coordinatePartial (translationTestingWeight χ δ ξ h) l x else 0)
      Integrable Qdot ∧∀A:Set E,(∫x in A,|Qdot x|) ≤ C*(|a|+(if b then δ⁻¹ else 0)) := by
  obtain ⟨Cd,hCd,hd⟩:=translationTestingWeight_derivative_L1_uniform hχ hnear hχb hcut
  let I:ℝ:=∫y:E,Real.exp (equalProfile ‖y‖)
  have hI:0 ≤ I:=integral_nonneg (fun _=>(Real.exp_pos _).le)
  refine ⟨9*I+Cd+1,by positivity,?_⟩
  intro δ hδ hδ1 ξ a h l b Qdot
  obtain ⟨hD,hDb⟩:=scaledTestingDilation_integrable_bound hχ.continuous hχb hδ ξ h
  obtain ⟨hS,hSb⟩:=hd δ hδ hδ1 ξ h l
  cases b with
  | false =>
    have hq:Qdot=(fun x=>a*scaledTestingDilation χ δ ξ h x):=by
      funext x
      simp only [Qdot,Bool.false_eq_true,if_false,sub_zero]
    rw [hq]
    refine ⟨hD.const_mul a,?_⟩
    intro A
    simp_rw [abs_mul]
    rw [integral_const_mul]
    have hb:=mul_le_mul_of_nonneg_left (hDb A) (abs_nonneg a)
    change _ ≤ (9*I+Cd+1)*(|a|+0)
    change |a| * (∫x in A,|scaledTestingDilation χ δ ξ h x|) ≤ |a| * (9*1*I) at hb
    nlinarith [abs_nonneg a]
  | true =>
    have hq:Qdot=(fun x=>a*scaledTestingDilation χ δ ξ h x-
        coordinatePartial (translationTestingWeight χ δ ξ h) l x):=by
      funext x
      simp only [Qdot,if_true]
    rw [hq]
    have hInt:Integrable (fun x=>a*scaledTestingDilation χ δ ξ h x-
        coordinatePartial (translationTestingWeight χ δ ξ h) l x):=(hD.const_mul a).sub hS
    refine ⟨hInt,?_⟩
    intro A
    have hle:(∫x in A,|a*scaledTestingDilation χ δ ξ h x-
        coordinatePartial (translationTestingWeight χ δ ξ h) l x|) ≤
        |a| * (∫x in A,|scaledTestingDilation χ δ ξ h x|)+
        ∫x in A,|coordinatePartial (translationTestingWeight χ δ ξ h) l x|:=by
      calc
        _ ≤ ∫x in A,|a*scaledTestingDilation χ δ ξ h x|+
            |coordinatePartial (translationTestingWeight χ δ ξ h) l x| :=
          integral_mono_ae hInt.abs.integrableOn
            (((hD.const_mul a).abs.add hS.abs).integrableOn)
            (ae_of_all _ (fun x=>by
              simpa only [sub_zero,zero_sub,abs_neg] using
                (abs_sub_le (a*scaledTestingDilation χ δ ξ h x) 0
                  (coordinatePartial (translationTestingWeight χ δ ξ h) l x))))
        _ = _ := by
          rw [integral_add (hD.const_mul a).abs.integrableOn hS.abs.integrableOn]
          simp_rw [abs_mul]
          rw [integral_const_mul]
    have hb:=add_le_add (mul_le_mul_of_nonneg_left (hDb A) (abs_nonneg a)) (hSb A)
    have hh:=hle.trans hb
    change _ ≤ |a| * (9*1*I)+Cd/δ at hh
    change _ ≤ (9*I+Cd+1)*(|a|+δ⁻¹)
    rw [div_eq_mul_inv] at hh
    nlinarith [abs_nonneg a,inv_pos.mpr hδ]


end RadialPower.Matching
