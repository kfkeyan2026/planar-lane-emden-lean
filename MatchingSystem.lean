import MatchingLeadingConstants
import MatchingBlockEquiv
import MatchingAmplitudeRatios
import FiniteExpansionActualCoefficientExpansion
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace RadialPower.Matching
open ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def shiftedCoefficient (p κ t : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  finiteCoefficientMap (1/p) κ (massRatioParameter globalSolution κ+t/p)

def configurationPhi {n : ℕ} (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) (i : Fin n) : ℝ :=
  R (ξ i)-∑ j ∈ Finset.univ.erase i,G (ξ i) (ξ j)

def leadingConfiguration {n : ℕ} (κ : ℝ) (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) : Fin n → ℝ×ℝ :=
  fun i => (2*Real.pi*configurationPhi R G ξ i+radialLambda κ,radialT κ)

/-- The literal finite-p matching equations. R and G are explicit geometry
arguments, to be instantiated by the canonical Robin and Green functions.
This definition imposes no geometric or residual estimates. -/
def matchingSystem {n : ℕ} (p κ : ℝ) (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) : Fin n → ℝ×ℝ :=
  fun i =>
    let c := shiftedCoefficient p κ (z i).2
    let L := fun j => p*concentrationRate κ+(z j).1
    let A := fun j => amplitudeU p (κ*p) (L j)
    let B := fun j => amplitudeV p (κ*p) (L j)
    (κ*p+c.2.1-c.1.1*L i+2*Real.pi*c.1.1*R (ξ i)-
       2*Real.pi*∑ j ∈ Finset.univ.erase i,
         (A j/A i)*(shiftedCoefficient p κ (z j).2).1.1*G (ξ i) (ξ j),
     p+c.2.2-c.1.2*L i+2*Real.pi*c.1.2*R (ξ i)-
       2*Real.pi*∑ j ∈ Finset.univ.erase i,
         (B j/B i)*(shiftedCoefficient p κ (z j).2).1.2*G (ξ i) (ξ j))

theorem concentrationRate_eq_inverse_radialB {κ : ℝ} (hκ : 0<κ) :
    concentrationRate κ=1/radialB κ := by
  have hb : radialB κ=2*(1+1/κ) := (massRatioParameter_masses globalSolution hκ).2
  rw [hb]
  dsimp [concentrationRate]
  field_simp
  ring

theorem shiftedCoefficient_eq_actual (p κ t : ℝ) (hp : 1<p) (hq : 1<κ*p) :
    let s := massRatioParameter globalSolution κ+t/p
    let a := globalPowerSolution p (κ*p) s hp hq
    shiftedCoefficient p κ t=((massA a,massB a),(tailC a,tailD a)) :=
  finiteCoefficientMap_eq_power_named p κ _ hp hq

def leadingMatchingSystem {n : ℕ} (κ : ℝ) (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) : Fin n → ℝ×ℝ :=
  fun i =>
    (radialJu κ-radialA κ*(z i).1-(radialAP κ/radialB κ)*(z i).2+
       2*Real.pi*radialA κ*configurationPhi R G ξ i,
     radialJv κ-radialB κ*(z i).1-(radialBP κ/radialB κ)*(z i).2+
       2*Real.pi*radialB κ*configurationPhi R G ξ i)

theorem leadingMatchingSystem_eq_block {n : ℕ} {κ : ℝ} (hκ : 0<κ)
    (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) :
    leadingMatchingSystem κ R G ξ z =
      -(radialBlockFamily n hκ (z-leadingConfiguration κ R G ξ)) := by
  have hc := actual_leading_constants_solve hκ
  ext i
  · change radialJu κ-radialA κ*(z i).1-(radialAP κ/radialB κ)*(z i).2+
        2*Real.pi*radialA κ*configurationPhi R G ξ i =
      -(radialA κ*((z i).1-(2*Real.pi*configurationPhi R G ξ i+radialLambda κ))+
        (radialAP κ/radialB κ)*((z i).2-radialT κ))
    nlinarith [hc.1]
  · change radialJv κ-radialB κ*(z i).1-(radialBP κ/radialB κ)*(z i).2+
        2*Real.pi*radialB κ*configurationPhi R G ξ i =
      -(radialB κ*((z i).1-(2*Real.pi*configurationPhi R G ξ i+radialLambda κ))+
        (radialBP κ/radialB κ)*((z i).2-radialT κ))
    nlinarith [hc.2]

def matchingResidual {n : ℕ} (p κ : ℝ) (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) : Fin n → ℝ×ℝ :=
  matchingSystem p κ R G ξ z-leadingMatchingSystem κ R G ξ z

theorem matchingSystem_zero_iff_perturbed {n : ℕ} (p : ℝ) {κ : ℝ} (hκ : 0<κ)
    (R : Plane → ℝ) (G : Plane → Plane → ℝ)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) :
    matchingSystem p κ R G ξ z=0 ↔
      radialBlockFamily n hκ (z-leadingConfiguration κ R G ξ)=matchingResidual p κ R G ξ z := by
  rw [matchingResidual,leadingMatchingSystem_eq_block hκ,sub_neg_eq_add]
  constructor
  · intro h
    rw [h,zero_add]
  · intro h
    have he : matchingSystem p κ R G ξ z+
        radialBlockFamily n hκ (z-leadingConfiguration κ R G ξ)=0+
        radialBlockFamily n hκ (z-leadingConfiguration κ R G ξ) := by
      simpa only [zero_add] using h.symm
    exact add_right_cancel he

end RadialPower.Matching
