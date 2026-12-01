import PaperSourceRobinExtraction
import PaperEndpointSourceCoefficients
import PaperEndpointSourceExchange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- Every actual endpoint concentration atom has its original coefficients, on the same common extracted subsequence. -/
theorem original_endpoint_source_extraction (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃ K : Set PlanarPDE.Plane, IsCompact K ∧ K⊆D.region ∧
      ∀ p q : ℕ→ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀n,Solution D (p n) (q n),
      Tendsto (fun n => q n/p n) atTop atTop →
      (∃ B : ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) →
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
            (β : Measure (closure D.region)).real {a}=A.weightU a := by
  obtain ⟨K,hKc,hKD,hbase⟩ := original_energy_source_robin_extraction D hg
  refine ⟨K,hKc,hKD,?_⟩
  intro p q hpt hqt Z hratio hB j hj
  obtain ⟨k,hk,L,hL,hEt,hp,hq,A,hμ,hν,α,β,hC⟩ := hbase p q hpt hqt Z hB j hj
  obtain ⟨B,hbound⟩ := hB
  refine ⟨k,hk,L,hL,hEt,hp,hq,A,hμ,hν,α,β,hC,?_⟩
  exact actual_endpoint_source_coefficients D hg A
    (fun n => p (j (k n))) (fun n => q (j (k n)))
    (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
    (hpt.comp (hj.comp hk).tendsto_atTop) (hqt.comp (hj.comp hk).tendsto_atTop)
    (fun n => Z (j (k n))) (fun n => hbound (j (k n))) hμ hν hKD
    α β hC.weakV hC.weakU hC.atomicV hC.atomicU (hratio.comp (hj.comp hk).tendsto_atTop)

/-- The opposite endpoint exchanges the source coefficients on the original actual atoms. -/
theorem original_opposite_endpoint_source_extraction (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃ K : Set PlanarPDE.Plane, IsCompact K ∧ K⊆D.region ∧
      ∀ p q : ℕ→ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀n,Solution D (p n) (q n),
      Tendsto (fun n => p n/q n) atTop atTop →
      (∃ B : ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) →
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
            (β : Measure (closure D.region)).real {a}=8*Real.pi := by
  obtain ⟨K,hKc,hKD,hbase⟩ := original_energy_source_robin_extraction D hg
  refine ⟨K,hKc,hKD,?_⟩
  intro p q hpt hqt Z hratio hB j hj
  obtain ⟨k,hk,L,hL,hEt,hp,hq,A,hμ,hν,α,β,hC⟩ := hbase p q hpt hqt Z hB j hj
  obtain ⟨B,hbound⟩ := hB
  refine ⟨k,hk,L,hL,hEt,hp,hq,A,hμ,hν,α,β,hC,?_⟩
  exact actual_endpoint_source_coefficients_opposite D hg A
    (fun n => p (j (k n))) (fun n => q (j (k n)))
    (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
    (hpt.comp (hj.comp hk).tendsto_atTop) (hqt.comp (hj.comp hk).tendsto_atTop)
    (fun n => Z (j (k n))) (fun n => hbound (j (k n))) hμ hν hKD
    α β hC.weakV hC.weakU hC.atomicV hC.atomicU (hratio.comp (hj.comp hk).tendsto_atTop)

end PlanarArxiv.Concentration
