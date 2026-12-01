import TransportFixedTestingC1
import TubeModulationTestingDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.Matching
open ReducedEquations ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A single literal BCF family is C1 at every point where the actual
matching family is C1; no openness of the set of such points is needed. -/
theorem actual_testing_bcf_pointwise_C1 {n : ℕ} {K : Set E} (hK : IsCompact K)
    {S : Set (Fin n → E)} {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠr in 𝓝 (0 : ℝ),χ r=1)
    (p κ : ℝ) (z : (Fin n → E) → Fin n → ℝ×ℝ)
    (hz : ∀ξ∈S,ContDiffAt ℝ 1 z ξ) :
    ∃Q : (Fin n → E) → (Fin n×Fin 2) → K →ᵇ ℝ,
      (∀ξ∈S,ContDiffAt ℝ 1 Q ξ) ∧ ∀β μ x,
      Q β μ x=translationTestingWeight χ
        (Real.exp (-physicalMatchingL p κ z μ.1 β)) (β μ.1) μ.2 x := by
  classical
  choose T hT hv using (fun j : Fin 2 => exists_testing_bcf_C1 hK hχ hnear j)
  let Q : (Fin n → E) → (Fin n×Fin 2) → K →ᵇ ℝ :=
    fun β μ => T μ.2 (physicalMatchingL p κ z μ.1 β,β μ.1)
  refine ⟨Q,?_,fun β μ x=>hv μ.2 _ x⟩
  intro ξ hξ
  apply contDiffAt_pi.mpr
  intro μ
  have hL : ContDiffAt ℝ 1 (physicalMatchingL p κ z μ.1) ξ :=
    contDiffAt_const.add ((contDiffAt_pi.mp (hz ξ hξ)) μ.1).fst
  exact (hT μ.2).contDiffAt.comp ξ (hL.prodMk (contDiffAt_apply ℝ E μ.1 ξ))

/-- Evaluation of the true BCF derivative agrees with the literal
fixed-space coordinate derivative. Equality on a parameter germ suffices. -/
theorem testing_bcf_coordinate_fderiv_eq {n : ℕ} {K : Set E}
    {χ : ℝ → ℝ} (p κ : ℝ) (z : (Fin n → E) → Fin n → ℝ×ℝ)
    (Q : (Fin n → E) → (Fin n×Fin 2) → K →ᵇ ℝ)
    {ξ : Fin n → E} (hQ : DifferentiableAt ℝ Q ξ)
    (hv : ∀ᶠβ in 𝓝 ξ,∀μ x,Q β μ x=translationTestingWeight χ
      (Real.exp (-physicalMatchingL p κ z μ.1 β)) (β μ.1) μ.2 x)
    (i : Fin n) (k : Fin 2) (μ : Fin n×Fin 2) (x : K) :
    (fderiv ℝ Q ξ (configurationCoordinateDirection i k)) μ x=
      deriv (fun t : ℝ => translationTestingWeight χ
        (Real.exp (-physicalMatchingL p κ z μ.1 (ξ+t • configurationCoordinateDirection i k)))
        ((ξ+t • configurationCoordinateDirection i k) μ.1) μ.2 x) 0 := by
  let v := configurationCoordinateDirection i k
  have hpath : HasDerivAt (fun t : ℝ => ξ+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hq := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  let ev : ((Fin n×Fin 2) → K →ᵇ ℝ) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousLinearMap.proj μ)
  have he := ev.hasFDerivAt.comp_hasDerivAt 0 hq
  have hv' : ∀ᶠt in 𝓝 (0 : ℝ),
      translationTestingWeight χ (Real.exp (-physicalMatchingL p κ z μ.1 (ξ+t • v)))
        ((ξ+t • v) μ.1) μ.2 x=ev (Q (ξ+t • v)) := by
    have hh := hpath.continuousAt.eventually (by simpa only [zero_smul,add_zero] using hv)
    filter_upwards [hh] with t ht
    exact (ht μ x).symm
  exact (he.congr_of_eventuallyEq hv').deriv.symm

end RadialPower.Matching
