import PaperGreenClosedC1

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

/-- Under exactly the original paired value-limit assumptions, both actual
finite Green fields are C1 on the literal closed domain off the finite centres.
The actual scaled residuals converge in within derivative uniformly on every
compact, including compacts contained entirely in the boundary. -/
theorem actual_green_pair_closed_C1 (D : Domain)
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

    : let C := closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))
      ContDiffOn ℝ 1 (fun z => ∑ a ∈ A.points,
        (α : Measure (closure D.region)).real {a}*Perron.green D hg z a) C ∧
      ContDiffOn ℝ 1 (fun z => ∑ a ∈ A.points,
        (β : Measure (closure D.region)).real {a}*Perron.green D hg z a) C ∧
      ∀ S : Set Plane, IsCompact S → S ⊆ closure D.region →
        (∀ a ∈ A.points, (a : Plane) ∉ S) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
          ‖fderivWithin ℝ (fun z => P (p n) (q n)*(Z n).u z-
            ∑ a ∈ A.points, (α : Measure (closure D.region)).real {a}*Perron.green D hg z a) C x‖ < ε ∧
          ‖fderivWithin ℝ (fun z => P (p n) (q n)*(Z n).v z-
            ∑ a ∈ A.points, (β : Measure (closure D.region)).real {a}*Perron.green D hg z a) C x‖ < ε := by
  have hFD : ∀ a ∈ A.points, (a : Plane) ∈ D.region := fun a ha => hKD (A.centers a ha)
  have hv (T : Set Plane) (hc : IsCompact T) (ht : T ⊆ closure D.region)
      (hf : ∀ a ∈ A.points, (a : Plane) ∉ T) :=
    actual_green_pair_C0 D hg A p q hp hq hpt hqt Z hB hμ hν hKD α β hα hβ hαa hβa hc ht hf
  have hd (T : Set Plane) (hc : IsCompact T) (ht : T ⊆ closure D.region)
      (hf : ∀ a ∈ A.points, (a : Plane) ∉ T) :=
    actual_green_pair_closure_gradient D hg A p q hp hq hpt hqt Z hB hμ hν hKD α β hα hβ hαa hβa hc ht hf
  obtain ⟨huc,hud⟩ := solution_green_closed_C1 D hg A.points Subtype.val
    (fun a => (α : Measure (closure D.region)).real {a}) hFD
    p q (fun n => P (p n) (q n)) hp hq Z (by
      intro T hc ht hf ε hε
      filter_upwards [hv T hc ht hf ε hε] with n hn x hx
      exact (hn x hx).1) (by
      intro T hc ht hf ε hε
      filter_upwards [hd T hc ht hf ε hε] with n hn x hx
      exact (hn x hx).1)
  obtain ⟨hvc,hvd⟩ := solution_green_closed_C1 D hg A.points Subtype.val
    (fun a => (β : Measure (closure D.region)).real {a}) hFD
    q p (fun n => P (p n) (q n)) hq hp (fun n => (Z n).exchange) (by
      intro T hc ht hf ε hε
      filter_upwards [hv T hc ht hf ε hε] with n hn x hx
      exact (hn x hx).2) (by
      intro T hc ht hf ε hε
      filter_upwards [hd T hc ht hf ε hε] with n hn x hx
      exact (hn x hx).2)
  refine ⟨huc,hvc,fun S hSc hS hSF ε hε => ?_⟩
  filter_upwards [hud S hSc hS hSF ε hε,hvd S hSc hS hSF ε hε] with n hn hm x hx
  exact ⟨hn x hx,hm x hx⟩

end PlanarArxiv.Concentration
