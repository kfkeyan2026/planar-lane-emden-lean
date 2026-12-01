import SharpHolderForcingAlgebra
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperC2HolderGlobal
import PaperC2HolderExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.SharpSchauder
open BoundaryGeometry BoundaryGeometry.HolderGeometry SchauderBridge
open LinearInverse NonlinearFixedPoint Residual ProjectedLinear Geometric Matching MatchingGreen
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

/-- The corrected potentials are Holder for the actual nonlinear
correction. The closed pair is tied to that same correction by literal
identity; no regularity is asserted for an arbitrary continuous pair. -/
theorem actual_correction_sharp_potentials_holder
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ→ℝ} {η C:ℝ} (a:ActualNonlinearCorrection d χ η C)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hzφ:EqOn (closedDatumExtension z.1) a.φ (closure Ω))
    (hzψ:EqOn (closedDatumExtension z.2) a.ψ (closure Ω))
    (hp:2<d.p) (hq:2<d.κ*d.p) {α:ℝ≥0} (hα:0<α) (hα1:α<1) :
    ∃ Ka Kb:ℝ≥0, HolderOnWith Ka α (d.sharpPotentialU z) (closure Ω) ∧
      HolderOnWith Kb α (d.sharpPotentialV z) (closure Ω) := by
  have hUD := finite_C2_uniqueDiffOn_closure hΩ hgraph
  obtain ⟨KU,hKU⟩ := h01_closedC1_holder hΩ hb hUD a.poissonU.1 a.correctedU_C1 hα hα1
  obtain ⟨KV,hKV⟩ := h01_closedC1_holder hΩ hb hUD a.poissonV.1 a.correctedV_C1 hα hα1
  have hA : ContDiff ℝ 1 (fun t:ℝ=>d.p*(max t 0)^(d.p-1)) :=
    (contDiff_const (c:=d.p)).mul (max_rpow_contDiff_one (by linarith : 1<d.p-1))
  have hB : ContDiff ℝ 1 (fun t:ℝ=>(d.κ*d.p)*(max t 0)^(d.κ*d.p-1)) :=
    (contDiff_const (c:=d.κ*d.p)).mul (max_rpow_contDiff_one (by linarith : 1<d.κ*d.p-1))
  obtain ⟨Ka,hKa⟩ := exists_holderOnWith_comp_of_contDiffOn_isCompact hb.isCompact_closure
    isOpen_univ hKV hα (mapsTo_univ _ _) hA.contDiffOn
  obtain ⟨Kb,hKb⟩ := exists_holderOnWith_comp_of_contDiffOn_isCompact hb.isCompact_closure
    isOpen_univ hKU hα (mapsTo_univ _ _) hB.contDiffOn
  refine ⟨Ka,Kb,?_,?_⟩
  · intro x hx y hy
    simp only [ActualLinearBackground.sharpPotentialU,hzψ hx,hzψ hy]
    exact hKa x hx y hy
  · intro x hx y hy
    simp only [ActualLinearBackground.sharpPotentialV,hzφ hx,hzφ hy]
    exact hKb x hx y hy

/-- Every genuine sharp solution with Holder forcing has Holder total
sources at the actual nonlinear background, including its literal common
finite multiplier. Closed C1 regularity is derived from that solution. -/
theorem actual_correction_sharp_total_sources_holder
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ→ℝ} {η C:ℝ} (a:ActualNonlinearCorrection d χ η C)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hzφ:EqOn (closedDatumExtension z.1) a.φ (closure Ω))
    (hzψ:EqOn (closedDatumExtension z.2) a.ψ (closure Ω))
    (hp:2<d.p) (hq:2<d.κ*d.p)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    {f g u v:E→ℝ} {c r:Fin N×Fin 2→ℝ}
    (hs:d.SharpSolution z χ f g u v c r)
    {α Kf Kg:ℝ≥0} (hα:0<α) (hα1:α<1)
    (hf:HolderOnWith Kf α f (closure Ω)) (hg:HolderOnWith Kg α g (closure Ω)) :
    ∃ KF KG:ℝ≥0,
      HolderOnWith KF α (fun x=>d.sharpPotentialU z x*v x+
        (f x+∑j,c j*d.testingWeight χ j x)) (closure Ω) ∧
      HolderOnWith KG α (fun x=>d.sharpPotentialV z x*u x+
        (g x+∑j,c j*d.testingWeight χ j x)) (closure Ω) := by
  obtain ⟨Ka,Kb,hKa,hKb⟩ := actual_correction_sharp_potentials_holder d a z hzφ hzψ hp hq hα hα1
  obtain ⟨_,_,hu1,hv1,_,_,_⟩ := d.sharpSolution_regularity z hχ hnear
    (hf.continuousOn hα) (hg.continuousOn hα) hs
  exact prescribed_total_sources_holder hΩ hb (finite_C2_uniqueDiffOn_closure hΩ hgraph)
    hs hu1 hv1 (fun _=>translationTestingWeight_contDiff hχ hnear _ _ _) hα hα1 hKa hKb hf hg

/-- The original sharp solution itself is C2,alpha on the full closure.
Only the actual nonlinear correction and original Holder data are inputs. -/
theorem actual_correction_sharp_solution_holder
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ→ℝ} {η C:ℝ} (a:ActualNonlinearCorrection d χ η C)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hzφ:EqOn (closedDatumExtension z.1) a.φ (closure Ω))
    (hzψ:EqOn (closedDatumExtension z.2) a.ψ (closure Ω))
    (hp:2<d.p) (hq:2<d.κ*d.p)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    {f g u v:E→ℝ} {c r:Fin N×Fin 2→ℝ}
    (hs:d.SharpSolution z χ f g u v c r)
    {α₀ α Kf Kg:ℝ≥0}
    (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα:0<α) (hα1:α<1) (hle:α≤α₀)
    (hf:HolderOnWith Kf α f (closure Ω)) (hg:HolderOnWith Kg α g (closure Ω)) :
    ∃ A B:ℝ,0<A ∧ 0<B ∧ ActualC2HolderBound (α:ℝ) (closure Ω) u A ∧
      ActualC2HolderBound (α:ℝ) (closure Ω) v B := by
  obtain ⟨KF,KG,hF,hG⟩ := actual_correction_sharp_total_sources_holder d a z hzφ hzψ
    hp hq hχ hnear hs hα hα1 hf hg
  obtain ⟨_,_,hu1,hv1,hu0,hv0,_⟩ := d.sharpSolution_regularity z hχ hnear
    (hf.continuousOn hα) (hg.continuousOn hα) hs
  obtain ⟨A,hA,hAu⟩ := original_poisson_C2Holder_global_holder_on hΩ hb
    (fun x hx=>(hholder x hx).of_exponent_le hle)
    (hF.continuousOn hα) hu1 hs.hPu hu0 hα hα1 hF
  obtain ⟨B,hB,hBv⟩ := original_poisson_C2Holder_global_holder_on hΩ hb
    (fun x hx=>(hholder x hx).of_exponent_le hle)
    (hG.continuousOn hα) hv1 hs.hPv hv0 hα hα1 hG
  exact ⟨A,B,hA,hB,hAu,hBv⟩

end PlanarArxiv.Construction
