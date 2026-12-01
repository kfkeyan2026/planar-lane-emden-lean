import PaperActualMassProduct
import PaperActualRobinBalance
import PaperGreenPairClosedC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectedLinear RadialPower.ReducedEquations
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane


/-- All conclusions of Proposition 2.8 refer to the actual source measures,
the same energy atoms, and genuine closed-domain C1 convergence. -/
structure SourceRobinConclusion (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {K : Set Plane} {L : ℝ} (A : AtomicEnergyData D K L)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (Z : ∀ n, Solution D (p n) (q n))
    (α β : FiniteMeasure (closure D.region)) : Prop where
  weights_equal : ∀ a ∈ A.points, A.weightU a=A.weightV a
  weakV : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
    domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n)) atTop (𝓝 α)
  weakU : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
    domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n) (hq n)) atTop (𝓝 β)
  atomicV : (α : Measure (closure D.region))=
    ∑ a ∈ A.points, ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a
  atomicU : (β : Measure (closure D.region))=
    ∑ a ∈ A.points, ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a
  positive : ∀ a ∈ A.points, 0 < (α : Measure (closure D.region)).real {a} ∧
    0 < (β : Measure (closure D.region)).real {a}
  product : ∀ a ∈ A.points,
    (α : Measure (closure D.region)).real {a}*(β : Measure (closure D.region)).real {a}=
      8*Real.pi*A.weightU a
  balance : ∀ a ∈ A.points,
    ((α : Measure (closure D.region)).real {a}*(β : Measure (closure D.region)).real {a}) •
      DeGiorgi.smoothGradField (Perron.robinValue D hg) a =
      ∑ b ∈ A.points.erase a,
        ((α : Measure (closure D.region)).real {a}*(β : Measure (closure D.region)).real {b}+
         (β : Measure (closure D.region)).real {a}*(α : Measure (closure D.region)).real {b}) •
          DeGiorgi.smoothGradField (fun x => Perron.green D hg x b) a
  solutions_C1 : ∀ n, ContDiffOn ℝ 1 (Z n).u (closure D.region) ∧
    ContDiffOn ℝ 1 (Z n).v (closure D.region)
  fields_C1 : let C := closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))
    ContDiffOn ℝ 1 (fun z => ∑ a ∈ A.points,
      (α : Measure (closure D.region)).real {a}*Perron.green D hg z a) C ∧
    ContDiffOn ℝ 1 (fun z => ∑ a ∈ A.points,
      (β : Measure (closure D.region)).real {a}*Perron.green D hg z a) C
  values : ∀ S : Set Plane, IsCompact S → S ⊆ closure D.region →
    (∀ a ∈ A.points, (a : Plane) ∉ S) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |P (p n) (q n)*(Z n).u x-∑ a ∈ A.points,
        (α : Measure (closure D.region)).real {a}*Perron.green D hg x a| < ε ∧
      |P (p n) (q n)*(Z n).v x-∑ a ∈ A.points,
        (β : Measure (closure D.region)).real {a}*Perron.green D hg x a| < ε
  derivatives : let C := closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))
    ∀ S : Set Plane, IsCompact S → S ⊆ closure D.region →
      (∀ a ∈ A.points, (a : Plane) ∉ S) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
        ‖fderivWithin ℝ (fun z => P (p n) (q n)*(Z n).u z-
          ∑ a ∈ A.points, (α : Measure (closure D.region)).real {a}*Perron.green D hg z a) C x‖ < ε ∧
        ‖fderivWithin ℝ (fun z => P (p n) (q n)*(Z n).v z-
          ∑ a ∈ A.points, (β : Measure (closure D.region)).real {a}*Perron.green D hg z a) C x‖ < ε

theorem actual_source_robin_conclusion (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {K : Set Plane} {L : ℝ} (A : AtomicEnergyData D K L)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 A.measureV))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 A.measureU))
    (hKD : K ⊆ D.region)
    (α β : FiniteMeasure (closure D.region))
    (hα : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n)) atTop (𝓝 α))
    (hβ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n) (hq n)) atTop (𝓝 β))
    (hαa : (α : Measure (closure D.region))=
      ∑ a ∈ A.points, ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a)
    (hβa : (β : Measure (closure D.region))=
      ∑ a ∈ A.points, ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a)


    : SourceRobinConclusion D hg A p q hp hq Z α β := by
  have he := actual_atomic_energy_equality D hg A p q hp hq hpt hqt Z hB hμ hν hKD α β hα hβ hαa hβa
  have hm := fun a ha => actual_atomic_source_mass_product D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa (a:=a) ha
  have hc := actual_green_pair_closed_C1 D hg A p q hp hq hpt hqt Z hB hμ hν hKD α β hα hβ hαa hβa
  refine ⟨he,hα,hβ,hαa,hβa,?_,hm,?_,?_,⟨hc.1,hc.2.1⟩,?_,hc.2.2⟩
  · intro a ha
    have hθ : 0 < A.weightU a := (by unfold atomMass; positivity : 0 < atomMass).trans_le (A.lowerU a ha)
    have hprod : 0 < (α : Measure (closure D.region)).real {a}*(β : Measure (closure D.region)).real {a} := by
      rw [hm a ha]
      positivity
    have hα0 : 0 ≤ (α : Measure (closure D.region)).real {a} := measureReal_nonneg
    have hβ0 : 0 ≤ (β : Measure (closure D.region)).real {a} := measureReal_nonneg
    constructor <;> nlinarith
  · exact fun a ha => actual_weighted_robin_balance D hg A p q hp hq hpt hqt Z hB hμ hν hKD
      α β hα hβ hαa hβa ha
  · exact fun n => BoundaryRegularity.solution_closed_C1 D hg (hp n) (hq n) (Z n)
  · exact fun S hSc hS hSF => actual_green_pair_C0 D hg A p q hp hq hpt hqt Z hB hμ hν hKD
      α β hα hβ hαa hβa hSc hS hSF

/-- Proposition 2.8 over the actual energy data extracted in Proposition 2.6. Only the source subsequence is further extracted. -/
theorem proposition_2_8 (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {K : Set Plane} {L : ℝ} (A : AtomicEnergyData D K L)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 A.measureV))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 A.measureU))
    (hKD : K ⊆ D.region)

    : (∀ a ∈ A.points, A.weightU a=A.weightV a) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ α β : FiniteMeasure (closure D.region),
        SourceRobinConclusion D hg A (p ∘ k) (q ∘ k) (fun n => hp (k n)) (fun n => hq (k n))
          (fun n => Z (k n)) α β := by
  obtain ⟨k,hk,α,β,hα,hβ,hαa,hβa⟩ :=
    source_extraction_over_energy_data D A p q hp hq hpt hqt Z hB hμ hν
  have h := actual_source_robin_conclusion D hg A (p ∘ k) (q ∘ k)
    (fun n => hp (k n)) (fun n => hq (k n)) (hpt.comp hk.tendsto_atTop) (hqt.comp hk.tendsto_atTop)
    (fun n => Z (k n)) (fun n => hB (k n)) (hμ.comp hk.tendsto_atTop) (hν.comp hk.tendsto_atTop)
    hKD α β hα hβ hαa hβa
  exact ⟨h.weights_equal,k,hk,α,β,h⟩

end PlanarArxiv.Concentration
