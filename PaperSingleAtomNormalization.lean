import PaperNormalizedGreenC1
import PaperSourceTotalMass
import PaperSingleAtomConsequences
import RobinMinimumFiniteConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Both actual own-source-normalized probabilities converge to the same
Dirac mass and both actual normalized solutions converge to the original
Perron Green kernel in closed-domain local C1, with literal source integrals. -/
theorem actual_single_atom_own_mass_normalization (D : Domain)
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

    {a : closure D.region} (hpoints : A.points={a}) :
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
          (closure D.region \ {(a : Plane)}) x‖ < ε := by
  have hsingle := actual_singleton_mass_robin D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hpoints
  have hγ := hsingle.2.2.1
  have hη := hsingle.2.2.2.1
  have hP (n : ℕ) : 0 < P (p n) (q n) := by
    unfold P
    exact div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))
  have hα1 : (α : Measure (closure D.region))=
      ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a := by
    simpa only [hpoints,Finset.sum_singleton] using hαa
  have hβ1 : (β : Measure (closure D.region))=
      ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a := by
    simpa only [hpoints,Finset.sum_singleton] using hβa
  have hmassU := scaled_source_singleton_mass_tendsto D (fun n => (Z n).v)
    (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v) p (fun n => P (p n) (q n)) hp
    (fun n => (hP n).le) hα a hα1
  have hmassV := scaled_source_singleton_mass_tendsto D (fun n => (Z n).u)
    (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u) q (fun n => P (p n) (q n)) hq
    (fun n => (hP n).le) hβ a hβ1
  have hprobU := PlanarPDE.RobinMinimum.probability_tendsto_of_scaled_finite_tendsto D
    (fun n => (Z n).v) (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v)
    p (fun n => P (p n) (q n)) hp hP hγ a
    (by rw [←finite_singleton_atomic_eq α a hα1]; exact hα)
  have hprobV := PlanarPDE.RobinMinimum.probability_tendsto_of_scaled_finite_tendsto D
    (fun n => (Z n).u) (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u)
    q (fun n => P (p n) (q n)) hq hP hη a
    (by rw [←finite_singleton_atomic_eq β a hβ1]; exact hβ)
  have hsol (n : ℕ) := BoundaryRegularity.solution_closed_C1 D hg (hp n) (hq n) (Z n)
  have hfields := actual_green_pair_closed_C1 D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa
  simp only [hpoints,Finset.sum_singleton,Finset.coe_singleton,image_singleton] at hfields
  have hgreen : ContDiffOn ℝ 1 (fun z => Perron.green D hg z a)
      (closure D.region \ {(a : Plane)}) := by
    have hc : ContDiffOn ℝ 1 (fun z => ((α : Measure (closure D.region)).real {a})⁻¹ *
        ((α : Measure (closure D.region)).real {a}*Perron.green D hg z a))
        (closure D.region \ {(a : Plane)}) := contDiffOn_const.mul hfields.1
    simpa only [←mul_assoc,inv_mul_cancel₀ hγ.ne',one_mul] using hc
  have hUD : UniqueDiffOn ℝ (closure D.region \ {(a : Plane)}) :=
    (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg).inter isClosed_singleton.isOpen_compl
  refine ⟨fun n => ⟨(hsol n).1.div_const _,(hsol n).2.div_const _⟩,hprobU,hprobV,hgreen,?_⟩
  intro S hSc hS haS
  have hSC : S ⊆ closure D.region \ {(a : Plane)} := by
    intro x hx
    exact ⟨hS hx,fun h => haS (mem_singleton_iff.mp h ▸ hx)⟩
  have hSF : ∀ b ∈ A.points, (b : Plane) ∉ S := by
    simpa only [hpoints,Finset.mem_singleton,forall_eq] using haS
  have hv := actual_green_pair_C0 D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hSc hS hSF
  simp only [hpoints,Finset.sum_singleton] at hv
  have hd := hfields.2.2 S hSc hS (by simpa only [Finset.mem_singleton,forall_eq] using haS)
  have hu := compact_own_mass_closed_C1_limit hUD hSc hSC (fun n => (Z n).u)
    (fun z => Perron.green D hg z a) (fun n => P (p n) (q n))
    (fun n => ∫ y in D.region, (Z n).v y^(p n)) hγ.ne' (fun n => (hP n).ne')
    (fun n => (hsol n).1.mono sdiff_subset) hgreen hmassU
    (by intro ε hε; filter_upwards [hv ε hε] with n hn x hx; exact (hn x hx).1)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).1)
  have hvn := compact_own_mass_closed_C1_limit hUD hSc hSC (fun n => (Z n).v)
    (fun z => Perron.green D hg z a) (fun n => P (p n) (q n))
    (fun n => ∫ y in D.region, (Z n).u y^(q n)) hη.ne' (fun n => (hP n).ne')
    (fun n => (hsol n).2.mono sdiff_subset) hgreen hmassV
    (by intro ε hε; filter_upwards [hv ε hε] with n hn x hx; exact (hn x hx).2)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).2)
  intro ε hε
  filter_upwards [hu ε hε,hvn ε hε] with n hn hm x hx
  exact ⟨(hn x hx).1,(hn x hx).2,(hm x hx).1,(hm x hx).2⟩

end PlanarArxiv.Concentration
