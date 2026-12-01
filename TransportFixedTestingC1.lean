import TransportTestingJointC1
import TransportCompactBCFC1
import TransportActualCellDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

namespace RadialPower.Matching
open ReducedEquations ProjectedLinear TransportCorrection
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Literal testing weights on a fixed compact spatial domain depend C1
in the actual supremum norm on logarithmic scale and centre. -/
theorem exists_testing_bcf_C1 {K : Set Plane} (hK : IsCompact K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1) (j : Fin 2) :
    ∃ Q : (ℝ × Plane) → K →ᵇ ℝ, ContDiff ℝ 1 Q ∧
      ∀ a x, Q a x = translationTestingWeight χ (Real.exp (-a.1)) a.2 j x := by
  obtain ⟨Q, hQ, hv, _hd⟩ := compact_fiber_bcf_contDiff hK
    (fun a : (ℝ × Plane) × Plane =>
      translationTestingWeight χ (Real.exp (-a.1.1)) a.1.2 j a.2)
    (translation_testing_exp_joint_contDiff hχ hnear j)
  exact ⟨Q, hQ, hv⟩

/-- The same actual weight, represented by any bounded continuous family,
inherits C1 from the actual logarithmic matching scale. -/
theorem testing_bcf_parameter_contDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set Plane} (hK : IsCompact K) {U : Set X}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1) (j : Fin 2)
    (L : X → ℝ) (ξ : X → Plane)
    (hL : ContDiffOn ℝ 1 L U) (hξ : ContDiffOn ℝ 1 ξ U)
    (Q : X → K →ᵇ ℝ)
    (hQ : ∀ a x, Q a x = translationTestingWeight χ (Real.exp (-L a)) (ξ a) j x) :
    ContDiffOn ℝ 1 Q U := by
  obtain ⟨T, hT, hv⟩ := exists_testing_bcf_C1 hK hχ hnear j
  have heq : Q = fun a => T (L a, ξ a) := by
    funext a
    apply BoundedContinuousFunction.ext
    intro x
    rw [hQ, hv]
  rw [heq]
  exact hT.comp_contDiffOn (hL.prodMk hξ)

/-- All literal projection weights of the same matching configuration
have genuine BCF C1 parameter dependence. No regularity of the weight
family itself is an input. -/
theorem actual_testing_bcf_contDiffOn
    {n : ℕ} {K : Set Plane} (hK : IsCompact K)
    {U : Set (Fin n → Plane)} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1)
    (p κ : ℝ) (z : (Fin n → Plane) → Fin n → ℝ × ℝ)
    (hz : ContDiffOn ℝ 1 z U) :
    ∃ Q : (Fin n → Plane) → (Fin n × Fin 2) → K →ᵇ ℝ,
      ContDiffOn ℝ 1 Q U ∧ ∀ ξ ν x,
        Q ξ ν x = translationTestingWeight χ
          (Real.exp (-(physicalMatchingL p κ z ν.1 ξ))) (ξ ν.1) ν.2 x := by
  classical
  choose T hT he using (fun j : Fin 2 => exists_testing_bcf_C1 hK hχ hnear j)
  let Q : (Fin n → Plane) → (Fin n × Fin 2) → K →ᵇ ℝ :=
    fun ξ ν => T ν.2 (physicalMatchingL p κ z ν.1 ξ, ξ ν.1)
  refine ⟨Q,?_,fun ξ ν x => he ν.2 _ x⟩
  apply contDiffOn_pi.mpr
  intro ν
  have hL : ContDiffOn ℝ 1 (physicalMatchingL p κ z ν.1) U := by
    let L : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj ν.1)
    exact contDiffOn_const.add (L.contDiff.comp_contDiffOn hz)
  exact (hT ν.2).comp_contDiffOn
    (hL.prodMk (show ContDiffOn ℝ 1 (fun ξ : Fin n → Plane => ξ ν.1) U from
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Plane) ν.1).contDiff.contDiffOn))

end RadialPower.Matching
