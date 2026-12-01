import FiniteExpansionCentralProfileNorm
import FiniteExpansionCentralFinite
import FiniteExpansionFullLogRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem deriv_pair_fst_of_hasDerivAt {f : ℝ → ℝ×ℝ} {v : ℝ×ℝ} {s : ℝ}
    (h : HasDerivAt f v s) : deriv (fun x => (f x).1) s=v.1 :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h).deriv

theorem deriv_pair_snd_of_hasDerivAt {f : ℝ → ℝ×ℝ} {v : ℝ×ℝ} {s : ℝ}
    (h : HasDerivAt f v s) : deriv (fun x => (f x).2) s=v.2 :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h).deriv

/-- The actual s derivatives of arbitrary genuine finite-power solution
families have the full radial logarithmic norm remainder. -/
theorem finite_power_central_full_log_quadratic_remainder
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Ioc 0 δ,
      ∀ powerFamily : ∀ σ, PowerSolution (1/ρ) (κ/ρ) σ,
      radialLogNorm (fun r => deriv (fun σ => (powerFamily σ).u r) s-
        deriv (fun σ => (family σ).u r) s-
        ρ*deriv (fun σ => (correctorPairFamily family κ σ r).1) s)+
      radialLogNorm (fun r => deriv (fun σ => (powerFamily σ).v r) s-
        deriv (fun σ => (family σ).v r) s-
        ρ*deriv (fun σ => (correctorPairFamily family κ σ r).2) s) ≤ C*ρ^2 := by
  change FiniteMass (family s) at hs
  obtain ⟨δ,C,hδ,hC,hb⟩ := (family s).ratioCentral_full_log_quadratic_remainder hs hκ
  obtain ⟨ε,hε,hfinite⟩ := finitePairFamily_hasDerivAt_from_ratioBranch family hs hκ
  refine ⟨min δ ε,C,lt_min hδ hε,hC,?_⟩
  intro ρ hρ powerFamily
  have hfd := hfinite ρ ⟨hρ.1,hρ.2.trans (min_le_right _ _)⟩ powerFamily
  have hU : EqOn (fun r => deriv (fun σ => (powerFamily σ).u r) s-
        deriv (fun σ => (family σ).u r) s-
        ρ*deriv (fun σ => (correctorPairFamily family κ σ r).1) s)
      (weightedProfileReal ((family s).complexPotentialDataU hs)
        (((family s).ratioCentralDerivative hs κ (Real.sqrt ρ)).1-
          ((family s).ratioCentralDerivative hs κ 0).1-ρ • ((family s).ratioCentralCoefficient hs κ).1)) (Ici 0) := by
    intro r hr
    have hf := deriv_pair_fst_of_hasDerivAt (hfd r hr)
    have he := deriv_pair_fst_of_hasDerivAt (entirePairFamily_hasDerivAt_from_ratioBranch family hs hκ hr)
    have hc := deriv_pair_fst_of_hasDerivAt (correctorPairFamily_hasDerivAt family hs hκ hr)
    dsimp only at hf he ⊢
    rw [hf,he,hc]
    simp only [Solution.realPairEvaluation_apply]
    simp only [←ComplexPotentialData.weightedRealEvaluation_apply, map_sub, map_smul, smul_eq_mul]
  have hV : EqOn (fun r => deriv (fun σ => (powerFamily σ).v r) s-
        deriv (fun σ => (family σ).v r) s-
        ρ*deriv (fun σ => (correctorPairFamily family κ σ r).2) s)
      (weightedProfileReal ((family s).complexPotentialDataV hs)
        (((family s).ratioCentralDerivative hs κ (Real.sqrt ρ)).2-
          ((family s).ratioCentralDerivative hs κ 0).2-ρ • ((family s).ratioCentralCoefficient hs κ).2)) (Ici 0) := by
    intro r hr
    have hf := deriv_pair_snd_of_hasDerivAt (hfd r hr)
    have he := deriv_pair_snd_of_hasDerivAt (entirePairFamily_hasDerivAt_from_ratioBranch family hs hκ hr)
    have hc := deriv_pair_snd_of_hasDerivAt (correctorPairFamily_hasDerivAt family hs hκ hr)
    dsimp only at hf he ⊢
    rw [hf,he,hc]
    simp only [Solution.realPairEvaluation_apply]
    simp only [←ComplexPotentialData.weightedRealEvaluation_apply, map_sub, map_smul, smul_eq_mul]
  rw [radialLogNorm_congr_on_nonnegative hU,radialLogNorm_congr_on_nonnegative hV]
  exact hb ρ ⟨hρ.1.le,hρ.2.trans (min_le_left _ _)⟩

end RadialPower

#print axioms RadialPower.deriv_pair_fst_of_hasDerivAt
#print axioms RadialPower.deriv_pair_snd_of_hasDerivAt
#print axioms RadialPower.finite_power_central_full_log_quadratic_remainder


