import CorrectionContinuousBranchIFT
import NonlinearBCFAugmentedDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Filter
open scoped Topology ContDiff BoundedContinuousFunction

namespace RadialPower.TransportCorrection
open NonlinearFixedPoint
variable {P X ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [TopologicalSpace X] [CompactSpace X] [Fintype ι]

/-- C1 data and the genuine unknown Jacobian upgrade the already selected
continuous zero branch of the actual positive-power map to C1. -/
theorem bcf_augmented_same_branch_contDiffAt
    (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (I : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (B : P → (X →ᵇ ℝ) × (X →ᵇ ℝ)) (Q : P → ι → X →ᵇ ℝ)
    (z : P → ((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) (a : P)
    (hB : ContDiffAt ℝ 1 B a) (hQ : ContDiffAt ℝ 1 Q a)
    (hz : ContinuousAt z a)
    (hzero : ∀ᶠ b in 𝓝 a, bcfAugmentedMap p q hp hq G I (B b) (Q b) (z b)=0)
    (hi : (bcfAugmentedDerivative p q hp hq G I (Q a) (z a).1).IsInvertible) :
    ContDiffAt ℝ 1 z a := by
  let F : P × (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) →
      (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) :=
    fun t => bcfAugmentedMap p q hp hq G I (B t.1) (Q t.1) t.2
  have hinput : ContDiffAt ℝ 1 (fun t : P × (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) =>
      ((B t.1,Q t.1),t.2)) (a,z a) :=
    ((hB.comp (a,z a) contDiffAt_fst).prodMk
      (hQ.comp (a,z a) contDiffAt_fst)).prodMk contDiffAt_snd
  have hF : ContDiffAt ℝ 1 F (a,z a) :=
    (bcfAugmentedMap_contDiff p q hp hq G I).contDiffAt.comp (a,z a) hinput
  obtain ⟨e,he⟩ := hi
  apply continuous_zero_branch_contDiffAt_of_equiv F z a hF hz hzero e
  change HasFDerivAt (bcfAugmentedMap p q hp hq G I (B a) (Q a))
    (e : _ →L[ℝ] _) (z a)
  rw [he]
  exact hasFDerivAt_bcfAugmentedMap p q hp hq G I (B a) (Q a) (z a)

end RadialPower.TransportCorrection
