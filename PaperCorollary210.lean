import PaperEndpointFullMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- Complete original-assumption endpoint corollary: actual source
coefficients at every extracted atom, and point-independent lowest-energy
source masses and peak lower limit on the entire original sequence. -/
theorem corollary_2_10 (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃ K : Set PlanarPDE.Plane, IsCompact K ∧ K⊆D.region ∧
      ∀ p q : ℕ→ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀n,Solution D (p n) (q n),
      Tendsto (fun n => q n/p n) atTop atTop →
      (∃ B : ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) →
      (
      ∀ j : ℕ→ℕ, StrictMono j →
      ∃ k : ℕ→ℕ, StrictMono k ∧ ∃ L : ℝ, atomMass≤L ∧
        Tendsto (fun n=>P (p (j (k n))) (q (j (k n)))*solutionEnergy (Z (j (k n)))) atTop (𝓝 L) ∧
        ∃ hp : ∀n,2≤p (j (k n)), ∃ hq : ∀n,2≤q (j (k n)),
        ∃ A : AtomicEnergyData D K L,
        Tendsto (fun n=>Real.toNNReal (P (p (j (k n))) (q (j (k n)))) •
          domainPowerClosureFinite D (Z (j (k n))).v (Z (j (k n))).continuous_v
            (p (j (k n))+1) (by linarith [hp n])) atTop (𝓝 A.measureV) ∧
        Tendsto (fun n=>Real.toNNReal (P (p (j (k n))) (q (j (k n)))) •
          domainPowerClosureFinite D (Z (j (k n))).u (Z (j (k n))).continuous_u
            (q (j (k n))+1) (by linarith [hq n])) atTop (𝓝 A.measureU) ∧
        ∃ α β : FiniteMeasure (closure D.region),
          SourceRobinConclusion D hg A
            (fun n => p (j (k n))) (fun n => q (j (k n)))
            (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
            (fun n => Z (j (k n))) α β ∧
          ∀ a ∈ A.points, (α : Measure (closure D.region)).real {a}=8*Real.pi ∧
            (β : Measure (closure D.region)).real {a}=A.weightU a) ∧
      (Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass) →
    Tendsto (fun n => p n*solutionEnergy (Z n)) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    Tendsto (fun n => p n*(∫ x in D.region, ((Z n).v x)^(p n))) atTop (𝓝 (4*Real.pi)) ∧
    Tendsto (fun n => p n*(∫ x in D.region, ((Z n).u x)^(q n))) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    ((Real.exp 1 : ℝ) : EReal) ≤ liminf (fun n => ((peak D (Z n).v : ℝ) : EReal)) atTop) := by
  obtain ⟨K,hKc,hKD,hbase⟩ := original_endpoint_source_extraction D hg
  refine ⟨K,hKc,hKD,?_⟩
  intro p q hpt hqt Z hratio hB
  refine ⟨hbase p q hpt hqt Z hratio hB,?_⟩
  intro hEt
  exact original_endpoint_lowest_mass_limits D hg p q hpt hqt Z hEt hratio

/-- Complete original-assumption endpoint corollary: actual source
coefficients at every extracted atom, and point-independent lowest-energy
source masses and peak lower limit on the entire original sequence. -/
theorem corollary_2_10_opposite (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃ K : Set PlanarPDE.Plane, IsCompact K ∧ K⊆D.region ∧
      ∀ p q : ℕ→ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀n,Solution D (p n) (q n),
      Tendsto (fun n => p n/q n) atTop atTop →
      (∃ B : ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) →
      (
      ∀ j : ℕ→ℕ, StrictMono j →
      ∃ k : ℕ→ℕ, StrictMono k ∧ ∃ L : ℝ, atomMass≤L ∧
        Tendsto (fun n=>P (p (j (k n))) (q (j (k n)))*solutionEnergy (Z (j (k n)))) atTop (𝓝 L) ∧
        ∃ hp : ∀n,2≤p (j (k n)), ∃ hq : ∀n,2≤q (j (k n)),
        ∃ A : AtomicEnergyData D K L,
        Tendsto (fun n=>Real.toNNReal (P (p (j (k n))) (q (j (k n)))) •
          domainPowerClosureFinite D (Z (j (k n))).v (Z (j (k n))).continuous_v
            (p (j (k n))+1) (by linarith [hp n])) atTop (𝓝 A.measureV) ∧
        Tendsto (fun n=>Real.toNNReal (P (p (j (k n))) (q (j (k n)))) •
          domainPowerClosureFinite D (Z (j (k n))).u (Z (j (k n))).continuous_u
            (q (j (k n))+1) (by linarith [hq n])) atTop (𝓝 A.measureU) ∧
        ∃ α β : FiniteMeasure (closure D.region),
          SourceRobinConclusion D hg A
            (fun n => p (j (k n))) (fun n => q (j (k n)))
            (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
            (fun n => Z (j (k n))) α β ∧
          ∀ a ∈ A.points, (α : Measure (closure D.region)).real {a}=A.weightU a ∧
            (β : Measure (closure D.region)).real {a}=8*Real.pi) ∧
      (Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass) →
    Tendsto (fun n => q n*solutionEnergy (Z n)) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    Tendsto (fun n => q n*(∫ x in D.region, ((Z n).v x)^(p n))) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    Tendsto (fun n => q n*(∫ x in D.region, ((Z n).u x)^(q n))) atTop (𝓝 (4*Real.pi)) ∧
    ((Real.exp 1 : ℝ) : EReal) ≤ liminf (fun n => ((peak D (Z n).u : ℝ) : EReal)) atTop) := by
  obtain ⟨K,hKc,hKD,hbase⟩ := original_opposite_endpoint_source_extraction D hg
  refine ⟨K,hKc,hKD,?_⟩
  intro p q hpt hqt Z hratio hB
  refine ⟨hbase p q hpt hqt Z hratio hB,?_⟩
  intro hEt
  exact original_opposite_endpoint_lowest_mass_limits D hg p q hpt hqt Z hEt hratio

end PlanarArxiv.Concentration
