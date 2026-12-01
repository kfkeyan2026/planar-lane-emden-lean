import TransportCorrectionEquationActual
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import TransportCorrectionEquationWeak
import PaperTransportCorrectionActualSourcePoisson
import PaperNonlinearCorrectedClassical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Geometric
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_background_residual_C1 {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    ContDiffOn ℝ 1 d.sumU Ω ∧ ContDiffOn ℝ 1 d.sumV Ω ∧
      ContDiffOn ℝ 1 d.residualU Ω ∧ ContDiffOn ℝ 1 d.residualV Ω := by
  have hU : ContDiffOn ℝ 1 d.sumU Ω :=
    ((ContDiffOn.sum (fun j _ => (d.hspec j).2.2.1)).mono subset_closure).of_le (by norm_num)
  have hV : ContDiffOn ℝ 1 d.sumV Ω :=
    ((ContDiffOn.sum (fun j _ => (d.hspec j).2.2.2.1)).mono subset_closure).of_le (by norm_num)
  have hn := actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  refine ⟨hU,hV,?_,?_⟩
  · apply ((ContDiffOn.sum (fun j _ => ((max_rpow_contDiff_one d.hp).comp
        ((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2.of_le (by norm_num))).contDiffOn)).sub
      ((max_rpow_contDiff_one d.hp).comp_contDiffOn hV)).congr
    intro x hx
    dsimp [ActualLinearBackground.residualU]
    rw [max_eq_left (show 0 ≤ d.sumV x from (hn x (subset_closure hx)).2.1)]
  · apply ((ContDiffOn.sum (fun j _ => ((max_rpow_contDiff_one d.hq).comp
        ((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1.of_le (by norm_num))).contDiffOn)).sub
      ((max_rpow_contDiff_one d.hq).comp_contDiffOn hU)).congr
    intro x hx
    dsimp [ActualLinearBackground.residualV]
    rw [max_eq_left (show 0 ≤ d.sumU x from (hn x (subset_closure hx)).1)]

/-- On the same original correction, the true ordinary parameter Poisson
equations combine with the genuine weak spatial commutator. All spatial
regularity is derived from the original correction and actual backgrounds. -/
theorem actual_nonlinear_transport_equation {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ : ℝ → ℝ} {η C : ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (a : ActualNonlinearCorrection d χ η C)
    (ζ du dv dU dV dsU dsV dR dS : E → ℝ)
    (DQ : Fin N×Fin 2 → E → ℝ) (dc : Fin N×Fin 2 → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hcζ : HasCompactSupport ζ) (hsζ : tsupport ζ⊆Ω)
    (hordinaryU : IsH01Poisson Ω
      (fun x => (d.p*(max (d.sumV x+a.ψ x) 0)^(d.p-1))*(dv x+dV x)+
        ∑j,dc j*d.testingWeight χ j x+∑j,a.c j*DQ j x-dsU x) du)
    (hordinaryV : IsH01Poisson Ω
      (fun x => ((d.κ*d.p)*(max (d.sumU x+a.φ x) 0)^(d.κ*d.p-1))*(du x+dU x)+
        ∑j,dc j*d.testingWeight χ j x+∑j,a.c j*DQ j x-dsV x) dv)
    (hrawU : ∀x∈Ω,dsU x=dR x+d.potentialU x*dV x)
    (hrawV : ∀x∈Ω,dsV x=dS x+d.potentialV x*dU x) (i : Fin 2) :
    let A := fun x => d.p*(max (d.sumV x+a.ψ x) 0)^(d.p-1)
    let B := fun x => (d.κ*d.p)*(max (d.sumU x+a.φ x) 0)^(d.κ*d.p-1)
    let f := fun x => du x+ζ x*classicalPartial a.φ i x
    let g := fun x => dv x+ζ x*classicalPartial a.ψ i x
    let HU := fun x => (A x-d.potentialU x)*(dV x+ζ x*classicalPartial d.sumV i x)-
      (dR x+ζ x*classicalPartial d.residualU i x)-transportCommutator ζ a.φ i x+
      ∑j,a.c j*(DQ j x+ζ x*classicalPartial (d.testingWeight χ j) i x)
    let HV := fun x => (B x-d.potentialV x)*(dU x+ζ x*classicalPartial d.sumU i x)-
      (dS x+ζ x*classicalPartial d.residualV i x)-transportCommutator ζ a.ψ i x+
      ∑j,a.c j*(DQ j x+ζ x*classicalPartial (d.testingWeight χ j) i x)
    IsH01Poisson Ω (fun x => A x*g x+HU x+∑j,dc j*d.testingWeight χ j x) f ∧
      IsH01Poisson Ω (fun x => B x*f x+HV x+∑j,dc j*d.testingWeight χ j x) g := by
  intro A B f g HU HV
  obtain ⟨hU,hV,hR,hS⟩ := actual_background_residual_C1 d
  obtain ⟨hφ,hψ⟩ := actual_nonlinear_correction_interior_C2 hχ hnear a
  obtain ⟨hPU,hPV⟩ := actual_nonlinear_correction_source_poisson a
  have hQ (j : Fin N×Fin 2) : ContDiffOn ℝ 1 (d.testingWeight χ j) Ω :=
    (translationTestingWeight_contDiff hχ hnear _ _ _).contDiffOn
  have hn := actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  constructor
  · exact nonlinear_correction_transport_weak_equation hΩ hb d.hp
      (d.testingWeight χ) DQ a.c dc hV hφ (a.hψ.mono subset_closure) hR hQ
      (fun x hx => (hn x (subset_closure hx)).2.1) hζ hcζ hsζ hPU hordinaryU hrawU i
  · exact nonlinear_correction_transport_weak_equation hΩ hb d.hq
      (d.testingWeight χ) DQ a.c dc hU hψ (a.hφ.mono subset_closure) hS hQ
      (fun x hx => (hn x (subset_closure hx)).1) hζ hcζ hsζ hPV hordinaryV hrawV i

end PlanarArxiv.Construction
