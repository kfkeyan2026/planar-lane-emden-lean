import PaperGeneralEnergyExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.AllPathSourceRobin
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- The general energy main theorem on the original C2 domain: attained
physical minimum, strict two-sided logarithmic deficit, common finite atoms
for every bounded-energy path, the limsup single-atom threshold, and global
Robin minimization for every concentration germ of near-minimal or least-
energy paths. The compact set is fixed before all paths and subsequences. -/
theorem original_general_energy_main (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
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
        ∀j:ℕ→ℕ,StrictMono j → GeneralEnergySubsequenceConclusion D hg K p q Z j) ∧
      (∀p q:ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z:∀n,Solution D (p n) (q n),
        Asymptotics.IsLittleO atTop
          (fun n=>solutionEnergy (Z n)-minimumEnergy D (p n) (q n))
          (fun n=>(P (p n) (q n)^2)⁻¹) →
        Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass) ∧
        ∀j:ℕ→ℕ,StrictMono j →
          GeneralEnergySubsequenceConclusion D hg K p q Z j ∧
          ∀a:closure D.region,EnergyConcentrationGerm D (p∘j) (q∘j) (fun n=>Z (j n)) a →
            (a:PlanarPDE.Plane)∈D.region ∧
            IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a)) ∧
      (∀p q:ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z:∀n,Solution D (p n) (q n),(∀n,IsLeastEnergy (Z n)) →
        Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass) ∧
        ∀j:ℕ→ℕ,StrictMono j →
          GeneralEnergySubsequenceConclusion D hg K p q Z j ∧
          ∀a:closure D.region,EnergyConcentrationGerm D (p∘j) (q∘j) (fun n=>Z (j n)) a →
            (a:PlanarPDE.Plane)∈D.region ∧
            IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a)) := by
  obtain ⟨hex,_hbound,c,C,m₀,hc,hcC,hrate⟩:=GreenOperator.proposition_2_4 D hg hconn
  obtain ⟨K,hK,hKD,hpaths⟩:=original_general_energy_extraction D hg hconn
  refine ⟨c,C,m₀,K,hc,hcC,hK,hKD,?_,?_,hpaths,?_,?_⟩
  · intro p q hp hq
    obtain ⟨Z,hZ,_hE⟩:=hex p q hp hq
    exact ⟨Z,hZ,(minimumEnergy_eq_of_isLeastEnergy D hg hconn hp hq Z hZ).symm⟩
  · intro p q hp hq hm
    obtain ⟨Z,hZ,_hE⟩:=hex p q hp hq
    have hh:=hrate p q hp hq hm Z hZ
    rw [minimumEnergy_eq_of_isLeastEnergy D hg hconn hp hq Z hZ]
    simpa only [mul_div_assoc] using hh
  · intro p q hpt hqt Z hsmall
    have hE:=near_minimum_energy_scaled_tendsto D hg hconn p q hpt hqt Z hsmall
    obtain ⟨B,hB⟩:=hE.isBoundedUnder_le.bddAbove_range
    refine ⟨hE,?_⟩
    intro j hj
    refine ⟨hpaths p q hpt hqt Z ⟨B,fun n=>hB (mem_range_self n)⟩ j hj,?_⟩
    intro a ha
    exact near_minimum_every_concentration_point D hg hconn (p∘j) (q∘j)
      (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) (fun n=>Z (j n))
      (hsmall.comp_tendsto hj.tendsto_atTop) a ha
  · intro p q hpt hqt Z hleast
    have hE:=least_energy_scaled_tendsto D hg hconn p q hpt hqt Z hleast
    obtain ⟨B,hB⟩:=hE.isBoundedUnder_le.bddAbove_range
    refine ⟨hE,?_⟩
    intro j hj
    refine ⟨hpaths p q hpt hqt Z ⟨B,fun n=>hB (mem_range_self n)⟩ j hj,?_⟩
    intro a ha
    exact original_least_energy_robin_minimum D hg hconn (p∘j) (q∘j)
      (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) (fun n=>Z (j n))
      (fun n=>hleast (j n)) a ha

end PlanarArxiv.Concentration
