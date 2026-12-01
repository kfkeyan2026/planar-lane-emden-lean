import MatchingShiftedSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff BigOperators
namespace RadialPower.Matching
open ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem entire_coefficient_mass_pair (s : ℝ) :
    (entireCoefficientMap globalSolution s).1=
      (shootingMassA globalSolution s,shootingMassB globalSolution s) := by
  simp [entireCoefficientMap,Solution.entireMomentTuple,momentInitialOffset,shootingMassA,shootingMassB]

theorem entire_coefficient_derivative_mass_pair {s : ℝ}
    (hs : s∈finiteMassParameters globalSolution) :
    (deriv (entireCoefficientMap globalSolution) s).1=
      (deriv (shootingMassA globalSolution) s,deriv (shootingMassB globalSolution) s) := by
  have hd := (entireCoefficientMap_contDiffAt globalSolution hs 1).differentiableAt (by norm_num)
  have hp := (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
  have hm := shooting_masses_contDiffAt globalSolution hs
  have hmass := ((hm.1.differentiableAt (by simp)).hasDerivAt).prodMk
    ((hm.2.differentiableAt (by simp)).hasDerivAt)
  have heq : (fun x=>(entireCoefficientMap globalSolution x).1)=
      fun x=>(shootingMassA globalSolution x,shootingMassB globalSolution x) :=
    funext entire_coefficient_mass_pair
  change HasDerivAt (fun x=>(entireCoefficientMap globalSolution x).1)
    (deriv (entireCoefficientMap globalSolution) s).1 s at hp
  rw [heq] at hp
  exact hp.unique hmass

/-- Exact scalar cancellation behind each component of the matching
residual, including every other-bubble amplitude ratio. -/
theorem matching_scalar_residual_identity {ι : Type*} (S : Finset ι)
    (p b ell t a ap g ai c c₀ R : ℝ) (rat mass geo : ι → ℝ)
    (hp : p≠0) :
    (p*(a/b)+c-ai*(p/b+ell)+2*Real.pi*ai*R-
        2*Real.pi*∑ j∈S,rat j*mass j*geo j)-
      (c₀-g/b-a*ell-(ap/b)*t+2*Real.pi*a*(R-∑ j∈S,geo j)) =
      (c-c₀)-(ai-a)*ell-(p/b)*(ai-a-(t*ap+g)/p)+
        2*Real.pi*(ai-a)*R-
        2*Real.pi*∑ j∈S,((rat j-1)*mass j+(mass j-a))*geo j := by
  have hsum : (∑ j∈S,((rat j-1)*mass j+(mass j-a))*geo j)=
      (∑ j∈S,rat j*mass j*geo j)-a*(∑ j∈S,geo j) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum]
  field_simp
  ring

/-- The actual residual rewritten entirely as coefficient differences,
quadratic shifted errors times p, and amplitude-ratio differences. -/
def expandedMatchingResidual {n : ℕ} (p κ : ℝ) (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) : Fin n → ℝ×ℝ :=
  fun i=>
    let c := shiftedCoefficient p κ (z i).2
    let c₀ := entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)
    let e := shiftedCoefficientError p κ (z i).2
    let L := fun j=>p*concentrationRate κ+(z j).1
    let A := fun j=>amplitudeU p (κ*p) (L j)
    let B := fun j=>amplitudeV p (κ*p) (L j)
    ((c.2.1-c₀.2.1)-(c.1.1-radialA κ)*(z i).1-(p/radialB κ)*e.1.1+
      2*Real.pi*(c.1.1-radialA κ)*R (ξ i)-
      2*Real.pi*∑ j∈Finset.univ.erase i,
        ((A j/A i-1)*(shiftedCoefficient p κ (z j).2).1.1+
          ((shiftedCoefficient p κ (z j).2).1.1-radialA κ))*G (ξ i) (ξ j),
     (c.2.2-c₀.2.2)-(c.1.2-radialB κ)*(z i).1-(p/radialB κ)*e.1.2+
      2*Real.pi*(c.1.2-radialB κ)*R (ξ i)-
      2*Real.pi*∑ j∈Finset.univ.erase i,
        ((B j/B i-1)*(shiftedCoefficient p κ (z j).2).1.2+
          ((shiftedCoefficient p κ (z j).2).1.2-radialB κ))*G (ξ i) (ξ j))

theorem matchingResidual_eq_expanded {n : ℕ} {p κ : ℝ} (hp : p≠0) (hκ : 0<κ)
    (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) :
    matchingResidual p κ R G ξ z=expandedMatchingResidual p κ R G ξ z := by
  have hs := (massRatioParameter_spec globalSolution hκ).1
  have hm := entire_coefficient_mass_pair (massRatioParameter globalSolution κ)
  have hd := entire_coefficient_derivative_mass_pair hs
  have hab : radialA κ/radialB κ=κ := (massRatioParameter_spec globalSolution hκ).2
  have hb : radialB κ≠0 := (radial_coefficients_signs hκ).2.1.ne'
  have hsc := concentrationRate_eq_inverse_radialB hκ
  have heU (t : ℝ) : (shiftedCoefficientError p κ t).1.1=
      (shiftedCoefficient p κ t).1.1-radialA κ-
        (t*radialAP κ+(correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.1)/p := by
    change (shiftedCoefficient p κ t).1.1-
      (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1.1-
      (1/p)*(t*(deriv (entireCoefficientMap globalSolution) (massRatioParameter globalSolution κ)).1.1+
        (correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.1)=_
    rw [hm,hd]
    dsimp [radialA,radialAP]
    ring
  have heV (t : ℝ) : (shiftedCoefficientError p κ t).1.2=
      (shiftedCoefficient p κ t).1.2-radialB κ-
        (t*radialBP κ+(correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.2)/p := by
    change (shiftedCoefficient p κ t).1.2-
      (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1.2-
      (1/p)*(t*(deriv (entireCoefficientMap globalSolution) (massRatioParameter globalSolution κ)).1.2+
        (correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.2)=_
    rw [hm,hd]
    dsimp [radialB,radialBP]
    ring
  ext i
  · have hh := matching_scalar_residual_identity (Finset.univ.erase i) p (radialB κ) (z i).1
      (z i).2 (radialA κ) (radialAP κ)
      (correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.1
      (shiftedCoefficient p κ (z i).2).1.1 (shiftedCoefficient p κ (z i).2).2.1
      (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).2.1 (R (ξ i))
      (fun j=>amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1)/
        amplitudeU p (κ*p) (p*concentrationRate κ+(z i).1))
      (fun j=>(shiftedCoefficient p κ (z j).2).1.1) (fun j=>G (ξ i) (ξ j)) hp
    simpa only [matchingResidual,matchingSystem,leadingMatchingSystem,expandedMatchingResidual,
      Pi.sub_apply,Prod.fst_sub,radialJu,configurationPhi,heU,hab,hsc,mul_one_div,mul_comm p κ] using hh
  · have hh := matching_scalar_residual_identity (Finset.univ.erase i) p (radialB κ) (z i).1
      (z i).2 (radialB κ) (radialBP κ)
      (correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.2
      (shiftedCoefficient p κ (z i).2).1.2 (shiftedCoefficient p κ (z i).2).2.2
      (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).2.2 (R (ξ i))
      (fun j=>amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1)/
        amplitudeV p (κ*p) (p*concentrationRate κ+(z i).1))
      (fun j=>(shiftedCoefficient p κ (z j).2).1.2) (fun j=>G (ξ i) (ξ j)) hp
    simpa only [matchingResidual,matchingSystem,leadingMatchingSystem,expandedMatchingResidual,
      Pi.sub_apply,Prod.snd_sub,radialJv,configurationPhi,heV,div_self hb,mul_one,hsc,mul_one_div] using hh

end RadialPower.Matching
