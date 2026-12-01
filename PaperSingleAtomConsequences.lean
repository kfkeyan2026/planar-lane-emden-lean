import PaperActualMassProduct
import PaperActualRobinBalance
import PaperSingleAtomAlgebra
import PaperSourceTotalMass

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

/-- At a singleton actual energy support, source positivity and Robin
criticality follow from the original scalar and translation identities. -/
theorem actual_singleton_mass_robin (D : Domain)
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

    {a : closure D.region} (hF : A.points={a}) :
    A.weightU a=L ∧ A.weightV a=L ∧
      0 < (α : Measure (closure D.region)).real {a} ∧
      0 < (β : Measure (closure D.region)).real {a} ∧
      (α : Measure (closure D.region)).real {a}*(β : Measure (closure D.region)).real {a}=
        8*Real.pi*L ∧ DeGiorgi.smoothGradField (Perron.robinValue D hg) a=0 := by
  classical
  have ha : a ∈ A.points := by rw [hF]; simp
  have hU : A.weightU a=L := by simpa only [hF,Finset.sum_singleton] using A.sumU
  have hV : A.weightV a=L := by simpa only [hF,Finset.sum_singleton] using A.sumV
  have hmass : 0 < atomMass := by unfold atomMass; positivity
  have hL : 0 < L := hU ▸ hmass.trans_le (A.lowerU a ha)
  have hprod := actual_atomic_source_mass_product D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa ha
  rw [hU] at hprod
  have hprodpos : 0 < (α : Measure (closure D.region)).real {a}*
      (β : Measure (closure D.region)).real {a} := by rw [hprod]; positivity
  have hapos : 0 < (α : Measure (closure D.region)).real {a} := by
    have hn : 0 ≤ (β : Measure (closure D.region)).real {a} := measureReal_nonneg
    nlinarith
  have hbpos : 0 < (β : Measure (closure D.region)).real {a} := by
    have hn : 0 ≤ (α : Measure (closure D.region)).real {a} := measureReal_nonneg
    nlinarith
  have hbal := actual_weighted_robin_balance D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa ha
  rw [hF,Finset.erase_singleton,Finset.sum_empty] at hbal
  exact ⟨hU,hV,hapos,hbpos,hprod,(smul_eq_zero.mp hbal).resolve_left hprodpos.ne'⟩

/-- Both own-source product quotients involve the literal domain source
integrals; their scaling limits come from the actual finite measures. -/
theorem actual_singleton_source_product_limits (D : Domain)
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
    Tendsto (fun n => (∫ x in D.region, ((Z n).v x)^(p n)) *
      (∫ x in D.region, ((Z n).u x)^(q n)) /
        (sigma (p n) (q n)*solutionEnergy (Z n))) atTop (𝓝 (4*Real.pi)) ∧
    Tendsto (fun n => (∫ x in D.region, ((Z n).v x)^(p n)) *
      (∫ x in D.region, ((Z n).u x)^(q n)) /
        (solutionEnergy (Z n))^2) atTop (𝓝 (8*Real.pi/L)) := by
  classical
  have hh := actual_singleton_mass_robin D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hF
  have ha : a ∈ A.points := by rw [hF]; simp
  have hmass : 0 < atomMass := by unfold atomMass; positivity
  have hL : 0 < L := hh.1 ▸ hmass.trans_le (A.lowerU a ha)
  have hP (n : ℕ) : 0 ≤ P (p n) (q n) := by
    unfold P
    exact (div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))).le
  have hαone : (α : Measure (closure D.region))=
      ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a := by
    simpa only [hF,Finset.sum_singleton] using hαa
  have hβone : (β : Measure (closure D.region))=
      ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a := by
    simpa only [hF,Finset.sum_singleton] using hβa
  have hmα := scaled_source_singleton_mass_tendsto D (fun n => (Z n).v)
    (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v) p (fun n => P (p n) (q n))
    hp hP hα a hαone
  have hmβ := scaled_source_singleton_mass_tendsto D (fun n => (Z n).u)
    (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u) q (fun n => P (p n) (q n))
    hq hP hβ a hβone
  exact own_source_product_limits p q (fun n => solutionEnergy (Z n)) _ _ hp hq hpt hqt hL
    hEt hmα hmβ hh.2.2.2.2.1

end PlanarArxiv.Concentration
