import ProjectionWeakPhysicalDirichlet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace RadialPower.ProjectionWeak

theorem gradient_L2_pairing {Ω : Set Plane} {u v : Plane → ℝ}
    (wu : DeGiorgi.MemW1pWitness 2 u Ω) (wv : DeGiorgi.MemW1pWitness 2 v Ω) :
    ⟪DeGiorgi.gradLpOfWitness wu,DeGiorgi.gradLpOfWitness wv⟫_ℝ =
      ∫ x in Ω, ⟪wu.weakGrad x,wv.weakGrad x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp wu.weakGrad_memLp,
    MemLp.coeFn_toLp wv.weakGrad_memLp] with x hux hvx
  simp only [DeGiorgi.gradLpOfWitness,hux,hvx]

/-- Orthogonality follows from the actual weak equation and genuine H01
trace difference. It is not supplied as an energy-minimization assumption. -/
theorem weak_harmonic_gradient_orthogonality {Ω : Set Plane} {h g : Plane → ℝ}
    (hh : IsWeakHarmonic Ω h) (wh : DeGiorgi.MemW1pWitness 2 h Ω)
    (wg : DeGiorgi.MemW1pWitness 2 g Ω)
    (htrace : DeGiorgi.MemH01 (fun x => h x-g x) Ω) :
    ⟪DeGiorgi.gradLpOfWitness wh,DeGiorgi.gradLpOfWitness wg⟫_ℝ =
      ‖DeGiorgi.gradLpOfWitness wh‖^2 := by
  have ht : DeGiorgi.MemH01 (fun x => h x+(-1)*g x) Ω := by
    simpa only [neg_one_mul,sub_eq_add_neg] using htrace
  have hz := hh.2 wh _ ht (wh.add (wg.smul (-1)))
  rw [← identityCoeff_bilinear,DeGiorgi.bilinFormOfCoeff_add_right,
    DeGiorgi.bilinFormOfCoeff_smul_right,identityCoeff_bilinear,identityCoeff_bilinear,
    ← gradient_L2_pairing,← gradient_L2_pairing,real_inner_self_eq_norm_sq] at hz
  linarith

/-- The genuine Dirichlet principle, with exact Pythagorean identity and
constant one for the actual L2 weak-gradient norm. -/
theorem weak_harmonic_gradient_energy {Ω : Set Plane} {h g : Plane → ℝ}
    (hh : IsWeakHarmonic Ω h) (wh : DeGiorgi.MemW1pWitness 2 h Ω)
    (wg : DeGiorgi.MemW1pWitness 2 g Ω)
    (htrace : DeGiorgi.MemH01 (fun x => h x-g x) Ω) :
    ‖DeGiorgi.gradLpOfWitness wg‖^2 =
      ‖DeGiorgi.gradLpOfWitness wh‖^2+
        ‖DeGiorgi.gradLpOfWitness wh-DeGiorgi.gradLpOfWitness wg‖^2 ∧
    ‖DeGiorgi.gradLpOfWitness wh‖ ≤ ‖DeGiorgi.gradLpOfWitness wg‖ := by
  have ho := weak_harmonic_gradient_orthogonality hh wh wg htrace
  have he := norm_sub_sq_real (DeGiorgi.gradLpOfWitness wh) (DeGiorgi.gradLpOfWitness wg)
  rw [ho] at he
  constructor
  · linarith
  · nlinarith [sq_nonneg ‖DeGiorgi.gradLpOfWitness wh-DeGiorgi.gradLpOfWitness wg‖,
      norm_nonneg (DeGiorgi.gradLpOfWitness wh),norm_nonneg (DeGiorgi.gradLpOfWitness wg)]

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.gradient_L2_pairing
#print axioms RadialPower.ProjectionWeak.weak_harmonic_gradient_orthogonality
#print axioms RadialPower.ProjectionWeak.weak_harmonic_gradient_energy
