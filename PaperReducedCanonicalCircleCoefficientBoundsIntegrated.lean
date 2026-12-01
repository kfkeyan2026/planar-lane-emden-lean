import ReducedCanonicalCircleCoefficientBoundsIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalCircleGradientC1Integrated

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

def circlePairCoefficientMap (cu cv:ℝ) : E×E→L[ℝ]E×E :=
  (cu • ContinuousLinearMap.fst ℝ E E).prod (cv • ContinuousLinearMap.snd ℝ E E)

theorem circlePairCoefficientMap_norm_le (cu cv:ℝ) :
    ‖circlePairCoefficientMap cu cv‖ ≤ |cu|+|cv| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  intro v
  change max ‖cu • v.1‖ ‖cv • v.2‖ ≤ (|cu|+|cv|)*‖v‖
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply max_le
  · exact (mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg cu)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg cv)) (norm_nonneg v))
  · exact (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg cv)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg cu)) (norm_nonneg v))

theorem canonicalCircleGradientPair_coefficients {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ρ cu cv:ℝ)
    (i:Fin N) (ξ:Fin N→E) (θ:ℝ) :
    canonicalCircleGradientPair hΩ hb hg ρ cu cv i ξ θ =
      circlePairCoefficientMap cu cv (canonicalCircleGradientPair hΩ hb hg ρ 1 1 i ξ θ) := by
  unfold canonicalCircleGradientPair
  rw [DeGiorgi.smoothGradField_smul,DeGiorgi.smoothGradField_smul]
  simp only [one_mul]
  rfl

/-- One constant controls all leading circle gradients and configuration
derivatives when the two actual outer coefficients range over a bounded set. -/
theorem canonicalCircleGradientPair_uniform_bounded_coefficients
    {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {B:ℝ} (hB:0≤B) :
    ∃C:ℝ,0<C ∧ ∀cu cv:ℝ,|cu|+|cv|≤B → ∀i:Fin N,∀ξ∈K,
      ∀θ∈Icc (-Real.pi) Real.pi,
      ‖canonicalCircleGradientPair hΩ hb hg ρ cu cv i ξ θ‖+
        ‖movingParameterDerivative
          (fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2)
          (ξ,θ)‖≤C := by
  obtain ⟨C,hC,hbound⟩ := canonicalCircleGradientPair_uniform_jets hΩ hb hg hholder hα₀ hα₀1 hρ 1 1
    hK hinside hsep
  refine ⟨1+B*C,by positivity,?_⟩
  intro cu cv hcc i ξ hξ θ hθ
  let A := fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ 1 1 i z.1 z.2
  let F := fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2
  let L := circlePairCoefficientMap cu cv
  have hL : ‖L‖≤B := (circlePairCoefficientMap_norm_le cu cv).trans hcc
  have he : F=(fun z=>L (A z)) :=
    funext (fun z=>canonicalCircleGradientPair_coefficients hΩ hb hg ρ cu cv i z.1 z.2)
  have hD := (canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ 1 1 hinside hsep i).2.2 ξ hξ θ
  have hDF := (canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv hinside hsep i).2.2 ξ hξ θ
  have hde : movingParameterDerivative F (ξ,θ)=L.comp (movingParameterDerivative A (ξ,θ)) := by
    have hc := L.hasFDerivAt.comp ξ hD
    have hh : HasFDerivAt (fun β=>F (β,θ)) (L.comp (movingParameterDerivative A (ξ,θ))) ξ := by
      rw [he]
      exact hc
    exact hDF.unique hh
  have hv : ‖F (ξ,θ)‖≤B*‖A (ξ,θ)‖ := by
    rw [he]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hd : ‖movingParameterDerivative F (ξ,θ)‖≤B*‖movingParameterDerivative A (ξ,θ)‖ := by
    rw [hde]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hh := mul_le_mul_of_nonneg_left (hbound i ξ hξ θ hθ) hB
  change ‖F (ξ,θ)‖+‖movingParameterDerivative F (ξ,θ)‖≤_
  dsimp only [A] at hv hd
  nlinarith

end PlanarArxiv.Construction
