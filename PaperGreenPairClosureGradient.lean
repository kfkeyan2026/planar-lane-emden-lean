import PaperGreenClosureRegular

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

/-- Actual paired Green-residual derivatives converge uniformly at the interior
points of every closed-domain compact target avoiding the energy centres.
This includes arbitrarily small distance to the original C2 boundary, but does
not assign an ambient derivative at the boundary points themselves. -/
theorem actual_green_pair_closure_gradient (D : Domain)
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
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D.region ∩ S,
      ‖fderiv ℝ (fun z => P (p n) (q n)*(Z n).u z-
        ∑ a ∈ A.points, (α : Measure (closure D.region)).real {a}*Perron.green D hg z a) x‖ < ε ∧
      ‖fderiv ℝ (fun z => P (p n) (q n)*(Z n).v z-
        ∑ a ∈ A.points, (β : Measure (closure D.region)).real {a}*Perron.green D hg z a) x‖ < ε := by
  have hFD : ∀ a ∈ A.points, (a : Plane) ∈ D.region := fun a ha => hKD (A.centers a ha)
  have hP (n : ℕ) : 0 ≤ P (p n) (q n) := by
    unfold P
    exact (div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))).le
  have hval (T : Set Plane) (hc : IsCompact T) (ht : T ⊆ closure D.region)
      (hf : ∀ a ∈ A.points, (a : Plane) ∉ T) :=
    actual_green_pair_C0 D hg A p q hp hq hpt hqt Z hB hμ hν hKD α β hα hβ hαa hβa hc ht hf
  have hsrc (T : Set Plane) (hc : IsCompact T) (ht : T ⊆ closure D.region)
      (hf : ∀ a ∈ A.points, (a : Plane) ∉ T) :=
    compact_sources_vanish D p q hp hq hpt hqt Z hB hμ hν hc ht (by
      intro a ha had
      have hn : (⟨a,had⟩ : closure D.region) ∉ A.points := fun h => hf _ h ha
      rw [A.atomicV,A.atomicU]
      exact ⟨finite_dirac_sum_singleton_zero A.points _ hn,
        finite_dirac_sum_singleton_zero A.points _ hn⟩)
  have hu := solution_green_residual_closure_gradient D hg A.points Subtype.val
    (fun a => (α : Measure (closure D.region)).real {a}) hFD
    p q (fun n => P (p n) (q n)) Z (by
      intro T hc ht hf ε hε
      filter_upwards [hval T hc ht hf ε hε] with n hn x hx
      exact (hn x hx).1) (by
      intro T hc ht hf ε hε
      filter_upwards [hsrc T hc ht hf ε hε] with n hn x hx
      rw [abs_of_nonneg (mul_nonneg (hP n) (Real.rpow_nonneg ((Z n).positive_v x hx.1).le _))]
      exact (hn x hx).1) hSc hS hSF
  have hv := solution_green_residual_closure_gradient D hg A.points Subtype.val
    (fun a => (β : Measure (closure D.region)).real {a}) hFD
    q p (fun n => P (p n) (q n)) (fun n => (Z n).exchange) (by
      intro T hc ht hf ε hε
      filter_upwards [hval T hc ht hf ε hε] with n hn x hx
      exact (hn x hx).2) (by
      intro T hc ht hf ε hε
      filter_upwards [hsrc T hc ht hf ε hε] with n hn x hx
      change |P (p n) (q n)*(Z n).u x^(q n)| < ε
      rw [abs_of_nonneg (mul_nonneg (hP n) (Real.rpow_nonneg ((Z n).positive_u x hx.1).le _))]
      exact (hn x hx).2) hSc hS hSF
  intro ε hε
  filter_upwards [hu ε hε,hv ε hε] with n hn hm x hx
  exact ⟨hn x hx,hm x hx⟩

end PlanarArxiv.Concentration
