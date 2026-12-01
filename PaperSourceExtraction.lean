import PaperSourceSupport
import PaperCommonConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration

theorem finite_dirac_sum_singleton_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (F : Finset X) (c : X → ℝ≥0∞)
    {a : X} (ha : a ∉ F) :
    (∑ b ∈ F, c b • Measure.dirac b) {a}=0 := by
  classical
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro b hb
  have hba : b ≠ a := fun h => ha (h ▸ hb)
  simp [Measure.smul_apply,Measure.dirac_apply',hba]

/-- Starting from the energy data of 2.6, a further subsequence has both
actual source limits on exactly the same allowed finite set of centers.
The two nonnegative coefficient arrays may contain zeros until the local
Pohozaev identities are established. -/
theorem source_extraction_over_energy_data (D : Domain)
    {K : Set PlanarPDE.Plane} {L : ℝ} (A : AtomicEnergyData D K L)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 A.measureV))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 A.measureU)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ α β : FiniteMeasure (closure D.region),
      Tendsto (fun n => Real.toNNReal (P (p (k n)) (q (k n))) •
        domainPowerClosureFinite D (Z (k n)).v (Z (k n)).continuous_v
          (p (k n)) (hp (k n))) atTop (𝓝 α) ∧
      Tendsto (fun n => Real.toNNReal (P (p (k n)) (q (k n))) •
        domainPowerClosureFinite D (Z (k n)).u (Z (k n)).continuous_u
          (q (k n)) (hq (k n))) atTop (𝓝 β) ∧
      (α : Measure (closure D.region)) =
        ∑ a ∈ A.points, ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a ∧
      (β : Measure (closure D.region)) =
        ∑ a ∈ A.points, ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a := by
  obtain ⟨k,hk,α,β,hα,hβ⟩ := actual_source_pair_subsequence D p q hp hq hpt hqt Z hB
  refine ⟨k,hk,α,β,hα,hβ,?_⟩
  apply actual_source_limits_atomic D (p ∘ k) (q ∘ k) (fun n => hp (k n)) (fun n => hq (k n))
    (hpt.comp hk.tendsto_atTop) (hqt.comp hk.tendsto_atTop) (fun n => Z (k n))
    (fun n => hB (k n)) A.measureV A.measureU α β
    (hμ.comp hk.tendsto_atTop) (hν.comp hk.tendsto_atTop) hα hβ A.points
  intro a ha
  constructor
  · rw [A.atomicV]
    exact finite_dirac_sum_singleton_zero A.points _ ha
  · rw [A.atomicU]
    exact finite_dirac_sum_singleton_zero A.points _ ha

end PlanarArxiv.Concentration
