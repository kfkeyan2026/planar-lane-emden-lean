import PaperGeneralEnergyMain
import PaperC2HolderSmallSlope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.AllPathSourceRobin
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped Topology ENNReal NNReal
namespace PlanarArxiv.Concentration

/-- The general energy main theorem on the original C2 domain: attained
physical minimum, strict two-sided logarithmic deficit, common finite atoms
for every bounded-energy path, the limsup single-atom threshold, and global
Robin minimization for every concentration germ of near-minimal or least-
energy paths. The compact set is fixed before all paths and subsequences. -/
theorem theorem_1_1 (D:Domain)
    {α₀:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α₀ D.region x)
    (hconn:IsPreconnected D.region) :
    ∃c C m₀:ℝ,∃K:Set PlanarPDE.Plane,0 < c ∧ c < C ∧ IsCompact K ∧ K⊆D.region ∧
      (∀p q:ℝ,2≤p → 2≤q → ∃Z:Solution D p q,
        IsLeastEnergy Z ∧ solutionEnergy Z=minimumEnergy D p q) ∧
      (∀p q:ℝ,2≤p → 2≤q → m₀ ≤ min p q →
        c*Real.log (min p q)/min p q≤atomMass-P p q*minimumEnergy D p q ∧
        atomMass-P p q*minimumEnergy D p q≤C*Real.log (min p q)/min p q) ∧
      (∀p q:ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z:∀n,Solution D (p n) (q n),
        (∃B:ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) →
        ∀j:ℕ→ℕ,StrictMono j → GeneralEnergySubsequenceConclusion D (fun x hx=>(hholder x hx).to_C2) K p q Z j) ∧
      (∀p q:ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z:∀n,Solution D (p n) (q n),
        Asymptotics.IsLittleO atTop
          (fun n=>solutionEnergy (Z n)-minimumEnergy D (p n) (q n))
          (fun n=>(P (p n) (q n)^2)⁻¹) →
        Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass) ∧
        ∀j:ℕ→ℕ,StrictMono j →
          GeneralEnergySubsequenceConclusion D (fun x hx=>(hholder x hx).to_C2) K p q Z j ∧
          ∀a:closure D.region,EnergyConcentrationGerm D (p∘j) (q∘j) (fun n=>Z (j n)) a →
            (a:PlanarPDE.Plane)∈D.region ∧
            IsLeast (Perron.robinValue D (fun x hx=>(hholder x hx).to_C2) '' D.region) (Perron.robinValue D (fun x hx=>(hholder x hx).to_C2) a)) ∧
      (∀p q:ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z:∀n,Solution D (p n) (q n),(∀n,IsLeastEnergy (Z n)) →
        Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass) ∧
        ∀j:ℕ→ℕ,StrictMono j →
          GeneralEnergySubsequenceConclusion D (fun x hx=>(hholder x hx).to_C2) K p q Z j ∧
          ∀a:closure D.region,EnergyConcentrationGerm D (p∘j) (q∘j) (fun n=>Z (j n)) a →
            (a:PlanarPDE.Plane)∈D.region ∧
            IsLeast (Perron.robinValue D (fun x hx=>(hholder x hx).to_C2) '' D.region) (Perron.robinValue D (fun x hx=>(hholder x hx).to_C2) a)) := by
  exact original_general_energy_main D (fun x hx=>(hholder x hx).to_C2) hconn

end PlanarArxiv.Concentration
