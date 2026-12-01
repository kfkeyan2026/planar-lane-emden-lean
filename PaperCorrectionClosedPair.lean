import PaperTransportCorrectionActualSourcePoisson
import PaperNonlinearFixedPointForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N→E)} {d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
  {χ : ℝ→ℝ} {η C : ℝ}

def ActualNonlinearCorrection.closedPair (a : ActualNonlinearCorrection d χ η C) :
    (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ) :=
  (closedContinuousDatum hb a.φ a.hφ.continuousOn,
   closedContinuousDatum hb a.ψ a.hψ.continuousOn)

theorem ActualNonlinearCorrection.closedPair_eq (a : ActualNonlinearCorrection d χ η C) :
    EqOn (closedDatumExtension a.closedPair.1) a.φ (closure Ω) ∧
    EqOn (closedDatumExtension a.closedPair.2) a.ψ (closure Ω) := by
  constructor <;> intro x hx <;>
    simp only [closedDatumExtension_apply _ x hx,ActualNonlinearCorrection.closedPair,
      closedContinuousDatum_apply]

/-- The same actual correction, represented on the closure, solves the original
projected linear equation with its actual nonlinear remainder forcing. -/
theorem ActualNonlinearCorrection.closedPair_solution (a : ActualNonlinearCorrection d χ η C) :
    let G := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq
      d.closedV d.closedU a.closedPair
    d.Solution χ (closedDatumExtension G.1) (closedDatumExtension G.2)
      (closedDatumExtension a.closedPair.1) (closedDatumExtension a.closedPair.2) a.c := by
  intro G
  obtain ⟨heU,heV⟩ := a.closedPair_eq
  have hUAE : a.φ =ᵐ[volume.restrict Ω] closedDatumExtension a.closedPair.1 := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact (heU (subset_closure hx)).symm
  have hVAE : a.ψ =ᵐ[volume.restrict Ω] closedDatumExtension a.closedPair.2 := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact (heV (subset_closure hx)).symm
  have hp := actual_nonlinear_correction_source_poisson a
  have hf := actual_closed_nonlinear_forcing_identity d a.closedPair
  have hn := actual_projected_sums_nonnegative hΩ hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV d.hspec
  refine ⟨(closedDatumExtension _).continuous.continuousOn,
    (closedDatumExtension _).continuous.continuousOn,?_,?_,?_⟩
  · apply isH01Poisson_source_congr hΩ (hp.1.congr_ae hUAE)
    intro x hx
    change _ = d.potentialU x*closedDatumExtension a.closedPair.2 x+
      (closedDatumExtension G.1 x+∑j,a.c j*d.testingWeight χ j x)
    rw [hf.1 x hx,←d.residual_eq_original.1 hx,heV (subset_closure hx)]
    dsimp only [physicalNonlinearRemainder,ActualLinearBackground.potentialU,projectedPotentialU]
    change _ = d.p*(d.sumV x)^(d.p-1)*a.ψ x+_
    rw [max_eq_left (show 0 ≤ d.sumV x from (hn x (subset_closure hx)).2.1)]
    ring
  · apply isH01Poisson_source_congr hΩ (hp.2.congr_ae hVAE)
    intro x hx
    change _ = d.potentialV x*closedDatumExtension a.closedPair.1 x+
      (closedDatumExtension G.2 x+∑j,a.c j*d.testingWeight χ j x)
    rw [hf.2 x hx,←d.residual_eq_original.2 hx,heU (subset_closure hx)]
    dsimp only [physicalNonlinearRemainder,ActualLinearBackground.potentialV,projectedPotentialV]
    change _ = (d.κ*d.p)*(d.sumU x)^(d.κ*d.p-1)*a.φ x+_
    rw [max_eq_left (show 0 ≤ d.sumU x from (hn x (subset_closure hx)).1)]
    ring
  · intro j
    calc
      _ = ∫x in Ω,d.testingWeight χ j x*(a.φ x+a.ψ x) := by
        apply integral_congr_ae
        filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
        rw [heU (subset_closure hx),heV (subset_closure hx)]
      _ = 0 := a.horth j

theorem ActualNonlinearCorrection.closedPair_norm (a : ActualNonlinearCorrection d χ η C) :
    ‖a.closedPair‖ ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  have he := a.closedPair_eq
  have h1 : ‖a.closedPair.1‖=starGauge Ω (fun _=>1) a.φ := by
    rw [←closedDatum_starGauge_one hb]
    exact starGauge_eq_of_eqOn (fun x hx=>he.1 (subset_closure hx))
  have h2 : ‖a.closedPair.2‖=starGauge Ω (fun _=>1) a.ψ := by
    rw [←closedDatum_starGauge_one hb]
    exact starGauge_eq_of_eqOn (fun x hx=>he.2 (subset_closure hx))
  have hh : ‖a.closedPair.1‖+‖a.closedPair.2‖ ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
    rw [h1,h2]
    exact a.small
  rw [Prod.norm_def]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans hh

end PlanarArxiv.Construction
