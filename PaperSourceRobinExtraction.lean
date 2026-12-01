import PaperProposition28

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- Full original-sequence entrance for Propositions 2.6 and 2.8. The compact
interior set is chosen before the exponent paths and every initial subsequence;
all source, Green and Robin conclusions hold on one common further subsequence. -/
theorem original_energy_source_robin_extraction (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃ K : Set PlanarPDE.Plane, IsCompact K ∧ K⊆D.region ∧
      ∀ p q : ℕ→ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀n,Solution D (p n) (q n),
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
            (fun n => Z (j (k n))) α β := by
  obtain ⟨K,hKc,hKD,hbase⟩ := proposition_2_6 D hg
  refine ⟨K,hKc,hKD,?_⟩
  intro p q hpt hqt Z hB j hj
  obtain ⟨k₀,hk₀,L,hL,hEt,hp,hq,A,hμ,hν⟩ := hbase p q hpt hqt Z hB j hj
  obtain ⟨B,hbound⟩ := hB
  obtain ⟨_,l,hl,α,β,hC⟩ := proposition_2_8 D hg A
    (fun n => p (j (k₀ n))) (fun n => q (j (k₀ n)))
    (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
    (hpt.comp (hj.comp hk₀).tendsto_atTop) (hqt.comp (hj.comp hk₀).tendsto_atTop)
    (fun n => Z (j (k₀ n))) (fun n => hbound (j (k₀ n))) hμ hν hKD
  exact ⟨k₀ ∘ l,hk₀.comp hl,L,hL,hEt.comp hl.tendsto_atTop,
    (fun n => hp (l n)),(fun n => hq (l n)),A,
    hμ.comp hl.tendsto_atTop,hν.comp hl.tendsto_atTop,α,β,hC⟩

end PlanarArxiv.Concentration
