import PaperNonlinearClosedBackground
import PaperNonlinearActualPotentialWeight
import ProjectionClassicalPointwisePoisson
import PaperActualContinuousEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine all-H01 projected equations, with actual C2 representatives,
yield a weighted bound for their literal spatial Laplacians. Every forcing
term and the common multiplier sum is included. -/
theorem actual_solution_laplacian_weight {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ→ℝ} (hχ:Continuous χ) (hχb:∀r,|χ r| ≤ 1)
    {σ CP M:ℝ} (hσ:σ ≤ 2) (hM:0 ≤ M)
    {f g u v:E→ℝ} {c:Fin N×Fin 2→ℝ}
    (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω))
    (hs:d.Solution χ f g u v c) (hu:ContDiffOn ℝ 2 u Ω) (hv:ContDiffOn ℝ 2 v Ω)
    (hub:∀x∈Ω,|u x|+|v x| ≤ M)
    (hpot:∀x∈Ω,0 ≤ d.potentialU x ∧ 0 ≤ d.potentialV x ∧
      d.potentialU x+d.potentialV x ≤ CP*residualWeight σ
        (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ x) :
    ∀x∈Ω,|Laplacian.laplacian u x|+|Laplacian.laplacian v x| ≤
      (CP*M+d.forcingSize σ f g+512*(∑j,|c j|))*residualWeight σ
        (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ x := by
  let δ:=fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))
  have hA:ContinuousOn d.potentialU (closure Ω):=
    (d.sumV_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hp]))).const_mul d.p
  have hB:ContinuousOn d.potentialV (closure Ω):=
    (d.sumU_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hq]))).const_mul (d.κ*d.p)
  have hQ:Continuous (fun x:E=>∑j,c j*d.testingWeight χ j x):=
    continuous_finsetSum _ (fun j _=>(translationTestingWeight_continuous hχ _ _ _).const_mul (c j))
  have hU:=poisson_pointwise_of_C2_representative hΩ
    (((hA.mul hs.hv).add (hf.add hQ.continuousOn)).mono subset_closure) hs.hPu hu EventuallyEq.rfl
  have hV:=poisson_pointwise_of_C2_representative hΩ
    (((hB.mul hs.hu).add (hg.add hQ.continuousOn)).mono subset_closure) hs.hPv hv EventuallyEq.rfl
  intro x hx
  have ha:0 ≤ d.potentialU x:=(hpot x hx).1
  have hd:0 ≤ d.potentialV x:=(hpot x hx).2.1
  have huM:|u x| ≤ M:=(le_add_of_nonneg_right (abs_nonneg _)).trans (hub x hx)
  have hvM:|v x| ≤ M:=(le_add_of_nonneg_left (abs_nonneg _)).trans (hub x hx)
  have hcoef:|d.potentialU x*v x|+|d.potentialV x*u x| ≤
      CP*M*residualWeight σ δ d.ξ x:=by
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hd]
    have h1:=mul_le_mul_of_nonneg_left hvM ha
    have h2:=mul_le_mul_of_nonneg_left huM hd
    have h3:=mul_le_mul_of_nonneg_right (hpot x hx).2.2 hM
    nlinarith
  have hsrc:=actual_linear_sources_weighted_bound hb hf hg hχb hσ δ
    (fun _=>Real.exp_pos _) d.ξ c x hx
  have htri:=abs_add_le (d.potentialU x*v x) (f x+∑j,c j*d.testingWeight χ j x)
  have htrj:=abs_add_le (d.potentialV x*u x) (g x+∑j,c j*d.testingWeight χ j x)
  have huabs:|Laplacian.laplacian u x|=
      |d.potentialU x*v x+(f x+∑j,c j*d.testingWeight χ j x)|:=by
    simpa only [Pi.add_apply,Pi.mul_apply,abs_neg] using congrArg abs (hU x hx).1
  have hvabs:|Laplacian.laplacian v x|=
      |d.potentialV x*u x+(g x+∑j,c j*d.testingWeight χ j x)|:=by
    simpa only [Pi.add_apply,Pi.mul_apply,abs_neg] using congrArg abs (hV x hx).1
  rw [huabs,hvabs]
  change |f x+∑j,c j*d.testingWeight χ j x|+|g x+∑j,c j*d.testingWeight χ j x| ≤
    (d.forcingSize σ f g+512*1*(∑j,|c j|))*residualWeight σ δ d.ξ x at hsrc
  nlinarith

end PlanarArxiv.Construction
