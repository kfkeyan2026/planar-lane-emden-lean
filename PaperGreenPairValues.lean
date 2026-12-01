import PaperEnergyCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Both actual scaled components converge in value, uniformly on every compact
subset of the closed domain avoiding the energy centres. All complementary-source
smallness is derived from the original energy bounds and energy weak limits. -/
theorem actual_green_pair_C0 (D : Domain)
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
    {S : Set Plane} (hSc : IsCompact S) (hS : S ⊆ closure D.region)
    (hSF : ∀ a ∈ A.points, (a : Plane) ∉ S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |P (p n) (q n)*(Z n).u x-
        ∑ a ∈ A.points, (α : Measure (closure D.region)).real {a}*Perron.green D hg x a| < ε ∧
      |P (p n) (q n)*(Z n).v x-
        ∑ a ∈ A.points, (β : Measure (closure D.region)).real {a}*Perron.green D hg x a| < ε := by
  obtain ⟨U,hU,hFU,χ,hχone,hχs,hsep,hχb⟩ := finite_atom_cutoff D A.points
    (fun a ha => hKD (A.centers a ha)) hSc hSF
  have hχF : ∀ a ∈ A.points, χ a=1 := fun a ha => hχone (hFU a ha)
  have hs := energy_cutoff_sources_vanish D A p q hp hq hpt hqt Z hB hμ hν hU hFU χ hχone
  have hP (n : ℕ) : 0 ≤ P (p n) (q n) := by
    unfold P
    exact (div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))).le
  have hu := actual_full_green_values D hg hSc hS χ χ.continuous hχs hsep
    (fun y _ => hχb y) p q (fun n => P (p n) (q n)) hp hq hP Z
    α hα A.points (fun a => (α : Measure (closure D.region)).real {a})
    (fun _ _ => measureReal_nonneg) hαa hχF (by
      intro ε hε
      filter_upwards [hs ε hε] with n hn y hy hχy
      exact (hn y hy hχy).1.le)
  have hv := actual_full_green_values D hg hSc hS χ χ.continuous hχs hsep
    (fun y _ => hχb y) q p (fun n => P (p n) (q n)) hq hp hP
    (fun n => (Z n).exchange) β hβ A.points
    (fun a => (β : Measure (closure D.region)).real {a})
    (fun _ _ => measureReal_nonneg) hβa hχF (by
      intro ε hε
      filter_upwards [hs ε hε] with n hn y hy hχy
      exact (hn y hy hχy).2.le)
  intro ε hε
  filter_upwards [hu ε hε,hv ε hε] with n hn hm x hx
  exact ⟨hn x hx,hm x hx⟩

end PlanarArxiv.Concentration
