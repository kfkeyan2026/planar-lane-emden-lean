import FiniteExpansionCentralTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem locally_even_sqrt_hasDerivWithinAt {f : ℝ → E}
    (hf : ContDiffAt ℝ 4 f 0) (he : (fun t => f (-t)) =ᶠ[𝓝 0] f) :
    HasDerivWithinAt (fun ρ => f (Real.sqrt ρ))
      ((1/2:ℝ) • iteratedDeriv 2 f 0) (Ici 0) 0 := by
  obtain ⟨δ,C,hδ,_,hb⟩ := locally_even_sqrt_quadratic_remainder hf he
  have hO : (fun ρ => f (Real.sqrt ρ)-f 0-ρ • ((1/2:ℝ) • iteratedDeriv 2 f 0))
      =O[𝓝[Ici 0] 0] (fun ρ : ℝ => ρ^2) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ρ hρ hρδ
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ρ)] using hb ρ ⟨hρ,hρδ.le⟩
  apply HasDerivWithinAt.of_isLittleO
  simpa only [Real.sqrt_zero,sub_zero] using hO.trans_isLittleO
    ((Asymptotics.isLittleO_pow_id (by norm_num : 1 < (2:ℕ)) (𝕜 := ℝ)).mono nhdsWithin_le_nhds)

end RadialPower

namespace RadialShooting

theorem Solution.ratioBranch_hasDerivWithinAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    HasDerivWithinAt (fun ρ => sol.ratioSquaredBranch hs κ (Real.sqrt ρ,0))
      (sol.ratioBranchCoefficient hs κ) (Ici 0) 0 := by
  have hc : ContDiffAt ℝ 4 (fun t => sol.ratioSquaredBranch hs κ (t,0)) 0 :=
    (sol.ratioSquaredBranch_contDiffAt hs 4 κ).comp
      (f := fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hz : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  exact RadialPower.locally_even_sqrt_hasDerivWithinAt hc
    (hz.eventually (sol.ratioSquaredBranch_even hs κ))

theorem Solution.ratioCentral_hasDerivWithinAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    HasDerivWithinAt (fun ρ => sol.ratioCentralDerivative hs κ (Real.sqrt ρ))
      (sol.ratioCentralCoefficient hs κ) (Ici 0) 0 :=
  RadialPower.locally_even_sqrt_hasDerivWithinAt
    (sol.ratioCentralDerivative_contDiffAt hs 4 κ) (sol.ratioCentralDerivative_even hs κ)

end RadialShooting

#print axioms RadialPower.locally_even_sqrt_hasDerivWithinAt
#print axioms RadialShooting.Solution.ratioBranch_hasDerivWithinAt
#print axioms RadialShooting.Solution.ratioCentral_hasDerivWithinAt
