import FiniteExpansionFinitePotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialShooting

/-- Every actual finite-power solution, represented in the weighted profile
space near an actual limiting solution, satisfies the actual IFT residual. -/
theorem Solution.squaredEquation_of_power_profiles {s σ p q t u : ℝ}
    (sol : Solution s) (a : RadialPower.PowerSolution p q σ)
    (hs : FiniteMass sol) (hp : 0 < p) (hq : 0 < q)
    (ht : t^2=1/p) (hu : u^2=1/q) (y : ComplexProfilePair)
    (hsmallU : ‖y.1‖ ≤ (sol.complexPotentialDataU hs).radius)
    (hsmallV : ‖y.2‖ ≤ (sol.complexPotentialDataV hs).radius)
    (heU : ∀ r : Ici (0:ℝ), y.1 r=((a.u r-sol.u r:ℝ):ℂ)/
      (globalLogWeight sol.sourceMajorant r:ℂ))
    (heV : ∀ r : Ici (0:ℝ), y.2 r=((a.v r-sol.v r:ℝ):ℂ)/
      (globalLogWeight sol.sourceMajorant r:ℂ)) :
    squaredImplicitEquation (sol.complexPotentialDataU hs) (sol.complexPotentialDataV hs)
      (((t,u),σ-s),y)=0 := by
  have hpotU := (sol.complexPotentialDataU hs).squaredPotential_of_power_profile hq hu a.u
    a.equation_u.continuous y.1 hsmallU heU
  have hpotV := (sol.complexPotentialDataV hs).squaredPotential_of_power_profile hp ht a.v
    a.equation_v.continuous y.2 hsmallV heV
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro r
    change y.1 r+(sol.complexPotentialDataV hs).squaredPotential (t,y.2) r-
      (sol.complexPotentialDataV hs).squaredPotential 0 r-
      (σ-s) • (sol.complexPotentialDataU hs).reciprocalWeight r=0
    rw [heU r,hpotV r,ComplexPotentialData.squaredPotential_zero_apply,
      ComplexPotentialData.reciprocalWeight_apply,Complex.real_smul]
    change ((a.u r-sol.u r:ℝ):ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)+
      (evenPotential (fun x => RadialPower.powerSource p (a.v x)) r:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)-
      (evenPotential (fun x => Real.exp (sol.v x)) r:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)-
      ((σ-s:ℝ):ℂ)*((1:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ))=0
    rw [←mul_div_assoc,mul_one,←add_div,←sub_div,←sub_div]
    have hn : ((a.u r-sol.u r:ℝ):ℂ)+
      (evenPotential (fun x => RadialPower.powerSource p (a.v x)) r:ℂ)-
      (evenPotential (fun x => Real.exp (sol.v x)) r:ℂ)-((σ-s:ℝ):ℂ)=0 := by
      push_cast
      have hac := congrArg (fun z : ℝ => (z:ℂ)) (a.potential_identity r.property).1
      have hsc := congrArg (fun z : ℝ => (z:ℂ)) (sol.potential_identity r.property).1
      push_cast at hac hsc
      linear_combination hac-hsc
    rw [hn,zero_div]
  · apply BoundedContinuousFunction.ext
    intro r
    change y.2 r+(sol.complexPotentialDataU hs).squaredPotential (u,y.1) r-
      (sol.complexPotentialDataU hs).squaredPotential 0 r=0
    rw [heV r,hpotU r,ComplexPotentialData.squaredPotential_zero_apply]
    change ((a.v r-sol.v r:ℝ):ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)+
      (evenPotential (fun x => RadialPower.powerSource q (a.u x)) r:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)-
      (evenPotential (fun x => Real.exp (sol.u x)) r:ℂ)/(globalLogWeight sol.sourceMajorant r:ℂ)=0
    rw [←add_div,←sub_div]
    have hn : ((a.v r-sol.v r:ℝ):ℂ)+
      (evenPotential (fun x => RadialPower.powerSource q (a.u x)) r:ℂ)-
      (evenPotential (fun x => Real.exp (sol.u x)) r:ℂ)=0 := by
      push_cast
      have hac := congrArg (fun z : ℝ => (z:ℂ)) (a.potential_identity r.property).2
      have hsc := congrArg (fun z : ℝ => (z:ℂ)) (sol.potential_identity r.property).2
      push_cast at hac hsc
      linear_combination hac-hsc
    rw [hn,zero_div]

end RadialShooting

#print axioms RadialShooting.Solution.squaredEquation_of_power_profiles
