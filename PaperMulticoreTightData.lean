import PaperMulticoreLocalSequenceSupply
import PaperMulticoreJointExtraction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

/-- A supplied actual blow-up limit, with tightness and necessary
asymptotics proved from the given atomic energy sequence. -/
structure TightPeakLimit (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n,0<p n) (hq : ∀ n,0<q n)
    (Z : ∀ n,Solution D (p n) (q n)) (A : EnergyAtoms D p q hp hq Z)
    (ξ : ℕ → Plane) (k₀ k₁ R : ℝ)
    extends JointPeakLimit D hg p q hp hq Z A ξ k₀ k₁ where
  localSequence : PositiveLocalSequence D
  p_eq : localSequence.p=p∘j
  q_eq : localSequence.q=q∘j
  solutionU_eq : ∀ n,(localSequence.solution n).u=(Z (j n)).u
  solutionV_eq : ∀ n,(localSequence.solution n).v=(Z (j n)).v
  center_eq : localSequence.ξ=ξ∘j
  scale_eq : localSequence.δ=peakScale Z ξ∘j
  amplitudeU_eq : localSequence.A=peakA Z ξ∘j
  amplitudeV_eq : localSequence.B=peakB Z ξ∘j
  radius_eq : localSequence.ρ=R/2
  normalizedU_eq : localSequence.U=fun n=>peakNormalizedU Z ξ (j n)
  normalizedV_eq : localSequence.V=fun n=>peakNormalizedV Z ξ (j n)
  localEnergyV : Tendsto (fun n=>Real.toNNReal (P (localSequence.p n) (localSequence.q n)) •
    domainPowerClosureFinite D (localSequence.solution n).v (localSequence.solution n).continuous_v
      (localSequence.p n+1) (by linarith [localSequence.p_pos n])) atTop (𝓝 energy.measureV)
  localEnergyU : Tendsto (fun n=>Real.toNNReal (P (localSequence.p n) (localSequence.q n)) •
    domainPowerClosureFinite D (localSequence.solution n).u (localSequence.solution n).continuous_u
      (localSequence.q n+1) (by linarith [localSequence.q_pos n])) atTop (𝓝 energy.measureU)
  tightness : localSequence.OrdinaryTightness
  necessary : ActualNecessaryLimits localSequence U V κ
  relativeHeight : ∀ n x,x∈ball (localSequence.ξ n) localSequence.ρ →
    (localSequence.solution n).u x/localSequence.A n+
    (localSequence.solution n).v x/localSequence.B n ≤ 3

end PlanarArxiv.Multicore
