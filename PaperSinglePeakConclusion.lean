import PaperSourceRobinExtraction
import PaperSingleAtomNormalization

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

/-- All single-peak conclusions refer to one common sequence and one
actual interior point. Every source mass is the literal domain integral. -/
structure SinglePeakConclusion (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (Z : ∀ n, Solution D (p n) (q n)) (L : ℝ) (a : closure D.region) : Prop where
  lower : atomMass ≤ L
  energyV : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
    domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
    atTop (𝓝 (Real.toNNReal L • (diracProba a).toFiniteMeasure))
  energyU : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
    domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
    atTop (𝓝 (Real.toNNReal L • (diracProba a).toFiniteMeasure))
  sources : ∃ γ η : ℝ, 0 < γ ∧ 0 < η ∧ γ*η=8*Real.pi*L ∧
    Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n))
      atTop (𝓝 (Real.toNNReal γ • (diracProba a).toFiniteMeasure)) ∧
    Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n) (hq n))
      atTop (𝓝 (Real.toNNReal η • (diracProba a).toFiniteMeasure)) ∧
    Tendsto (fun n => P (p n) (q n)*(∫ x in D.region, ((Z n).v x)^(p n))) atTop (𝓝 γ) ∧
    Tendsto (fun n => P (p n) (q n)*(∫ x in D.region, ((Z n).u x)^(q n))) atTop (𝓝 η)
  critical : DeGiorgi.smoothGradField (Perron.robinValue D hg) a=0
  product_sigma : Tendsto (fun n => (∫ x in D.region, ((Z n).v x)^(p n)) *
      (∫ x in D.region, ((Z n).u x)^(q n)) /
        (sigma (p n) (q n)*solutionEnergy (Z n))) atTop (𝓝 (4*Real.pi))
  product_energy : Tendsto (fun n => (∫ x in D.region, ((Z n).v x)^(p n)) *
      (∫ x in D.region, ((Z n).u x)^(q n)) /
        (solutionEnergy (Z n))^2) atTop (𝓝 (8*Real.pi/L))
  normalized :
    (∀ n, ContDiffOn ℝ 1 (fun z => (Z n).u z/(∫ y in D.region, (Z n).v y^(p n))) (closure D.region) ∧
      ContDiffOn ℝ 1 (fun z => (Z n).v z/(∫ y in D.region, (Z n).u y^(q n))) (closure D.region)) ∧
    Tendsto (fun n => domainPowerClosureProbability D (Z n).v (Z n).continuous_v (Z n).positive_v
      (p n) (hp n)) atTop (𝓝 (diracProba a)) ∧
    Tendsto (fun n => domainPowerClosureProbability D (Z n).u (Z n).continuous_u (Z n).positive_u
      (q n) (hq n)) atTop (𝓝 (diracProba a)) ∧
    ContDiffOn ℝ 1 (fun z => Perron.green D hg z a) (closure D.region \ {(a : Plane)}) ∧
    ∀ S : Set Plane, IsCompact S → S ⊆ closure D.region → (a : Plane) ∉ S →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
        |(Z n).u x/(∫ y in D.region, (Z n).v y^(p n))-Perron.green D hg x a| < ε ∧
        ‖fderivWithin ℝ (fun z => (Z n).u z/(∫ y in D.region, (Z n).v y^(p n))-Perron.green D hg z a)
          (closure D.region \ {(a : Plane)}) x‖ < ε ∧
        |(Z n).v x/(∫ y in D.region, (Z n).u y^(q n))-Perron.green D hg x a| < ε ∧
        ‖fderivWithin ℝ (fun z => (Z n).v z/(∫ y in D.region, (Z n).u y^(q n))-Perron.green D hg z a)
          (closure D.region \ {(a : Plane)}) x‖ < ε

theorem actual_single_peak_conclusion (D : Domain)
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

    (hEt : Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 L))
    {a : closure D.region} (hF : A.points={a}) :
    SinglePeakConclusion D hg p q hp hq Z L a := by
  classical
  have ha : a ∈ A.points := by rw [hF]; simp
  have hh := actual_singleton_mass_robin D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hF
  have hpair := actual_singleton_source_product_limits D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hEt hF
  have hn := actual_single_atom_own_mass_normalization D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hF
  have hαone : (α : Measure (closure D.region))=
      ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a := by
    simpa only [hF,Finset.sum_singleton] using hαa
  have hβone : (β : Measure (closure D.region))=
      ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a := by
    simpa only [hF,Finset.sum_singleton] using hβa
  have heV : A.measureV=Real.toNNReal L • (diracProba a).toFiniteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    change (A.measureV : Measure (closure D.region))=ENNReal.ofReal L • Measure.dirac a
    simpa only [hF,Finset.sum_singleton,hh.2.1] using A.atomicV
  have heU : A.measureU=Real.toNNReal L • (diracProba a).toFiniteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    change (A.measureU : Measure (closure D.region))=ENNReal.ofReal L • Measure.dirac a
    simpa only [hF,Finset.sum_singleton,hh.1] using A.atomicU
  have hP (n : ℕ) : 0 ≤ P (p n) (q n) := by
    unfold P
    exact (div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))).le
  refine ⟨hh.1 ▸ A.lowerU a ha,heV ▸ hμ,heU ▸ hν,?_,hh.2.2.2.2.2,hpair.1,hpair.2,hn⟩
  refine ⟨_,_,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,?_,?_,?_,?_⟩
  · rwa [←finite_singleton_atomic_eq α a hαone]
  · rwa [←finite_singleton_atomic_eq β a hβone]
  · exact scaled_source_singleton_mass_tendsto D (fun n => (Z n).v)
      (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v) p (fun n => P (p n) (q n))
      hp hP hα a hαone
  · exact scaled_source_singleton_mass_tendsto D (fun n => (Z n).u)
      (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u) q (fun n => P (p n) (q n))
      hq hP hβ a hβone

end PlanarArxiv.Concentration
