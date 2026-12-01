import PaperNonlinearActualCorrection
import LinearPoissonC1Regularity
import PaperActualProjectedPotentialC1
import LinearTestingWeightSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open LinearInverse ProjectionCell Residual ProjectedLinear ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual nonlinear corrected functions are classical in the interior.
The positive-part powers are C1 even where a corrected function crosses zero;
the real weak Poisson equation supplies the second derivatives. -/
theorem actual_nonlinear_correction_classical {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    {d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ:ℝ→ℝ} {η C:ℝ} (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠr in 𝓝 (0:ℝ),χ r=1) (a:ActualNonlinearCorrection d χ η C) :
    ContDiffOn ℝ 2 (fun x=>d.sumU x+a.φ x) Ω ∧
    ContDiffOn ℝ 2 (fun x=>d.sumV x+a.ψ x) Ω ∧
    ∀x∈Ω,
      -Laplacian.laplacian (fun y=>d.sumU y+a.φ y) x=
        (max (d.sumV x+a.ψ x) 0)^d.p+∑j,a.c j*d.testingWeight χ j x ∧
      -Laplacian.laplacian (fun y=>d.sumV y+a.ψ y) x=
        (max (d.sumU x+a.φ x) 0)^(d.κ*d.p)+∑j,a.c j*d.testingWeight χ j x := by
  have hQ:ContDiff ℝ 1 (fun x:E=>∑j,a.c j*d.testingWeight χ j x):=
    ContDiff.sum (fun j _=>
      (contDiff_const (c:=a.c j)).mul (translationTestingWeight_contDiff hχ hnear _ _ _))
  have hUc:=a.correctedU_C1.mono subset_closure
  have hVc:=a.correctedV_C1.mono subset_closure
  have hFU:=((max_rpow_contDiff_one d.hp).comp_contDiffOn hVc).add hQ.contDiffOn
  have hFV:=((max_rpow_contDiff_one d.hq).comp_contDiffOn hUc).add hQ.contDiffOn
  obtain ⟨hU2,hUeq⟩:=isH01Poisson_C1_interior_classical hΩ hb a.poissonU hUc hFU
  obtain ⟨hV2,hVeq⟩:=isH01Poisson_C1_interior_classical hΩ hb a.poissonV hVc hFV
  exact ⟨hU2,hV2,fun x hx=>⟨hUeq x hx,hVeq x hx⟩⟩

/-- The actual correction functions themselves inherit interior C2 from the
classical corrected solution and the genuine projected background. -/
theorem actual_nonlinear_correction_interior_C2 {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    {d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ:ℝ→ℝ} {η C:ℝ} (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠr in 𝓝 (0:ℝ),χ r=1) (a:ActualNonlinearCorrection d χ η C) :
    ContDiffOn ℝ 2 a.φ Ω ∧ ContDiffOn ℝ 2 a.ψ Ω := by
  obtain ⟨hU,hV,_⟩:=actual_nonlinear_correction_classical hχ hnear a
  have hPU:ContDiffOn ℝ 2 d.sumU Ω:=
    (ContDiffOn.sum (fun j _=>(d.hspec j).2.2.1)).mono subset_closure
  have hPV:ContDiffOn ℝ 2 d.sumV Ω:=
    (ContDiffOn.sum (fun j _=>(d.hspec j).2.2.2.1)).mono subset_closure
  exact ⟨by simpa only [add_sub_cancel_left] using hU.sub hPU,
    by simpa only [add_sub_cancel_left] using hV.sub hPV⟩

end PlanarArxiv.Construction
