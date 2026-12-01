import NonlinearBCFAugmentedMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Filter
open scoped Topology BoundedContinuousFunction

namespace RadialPower.NonlinearFixedPoint
variable {X ι : Type*} [TopologicalSpace X]

/-- Differentiating the actual bounded integral pairing retains both terms. -/
theorem hasDerivAt_bcfFiniteMoment
    (I : (X →ᵇ ℝ) →L[ℝ] ℝ) (Q : ℝ → ι → X →ᵇ ℝ)
    (w : ℝ → (X →ᵇ ℝ) × (X →ᵇ ℝ)) (DQ : ι → X →ᵇ ℝ)
    (dw : (X →ᵇ ℝ) × (X →ᵇ ℝ)) (t₀ : ℝ)
    (hQ : ∀ i, HasDerivAt (fun t => Q t i) (DQ i) t₀)
    (hw : HasDerivAt w dw t₀) :
    HasDerivAt (fun t => bcfFiniteMoment I (Q t) (w t))
      (fun i => I (DQ i*((w t₀).1+(w t₀).2)+Q t₀ i*(dw.1+dw.2))) t₀ := by
  apply hasDerivAt_pi.mpr
  intro i
  have hs : HasDerivAt (fun t => (w t).1+(w t).2) (dw.1+dw.2) t₀ :=
    (ContinuousLinearMap.fst ℝ (X →ᵇ ℝ) (X →ᵇ ℝ) +
      ContinuousLinearMap.snd ℝ (X →ᵇ ℝ) (X →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt t₀ hw
  exact I.hasFDerivAt.comp_hasDerivAt t₀ ((hQ i).mul hs)

/-- The moment of the derivative is generally nonzero: it is exactly the
negative pairing of the differentiated testing weight with the original correction. -/
theorem differentiated_bcf_zero_moments [Fintype ι]
    (I : (X →ᵇ ℝ) →L[ℝ] ℝ) (Q : ℝ → ι → X →ᵇ ℝ)
    (w : ℝ → (X →ᵇ ℝ) × (X →ᵇ ℝ)) (DQ : ι → X →ᵇ ℝ)
    (dw : (X →ᵇ ℝ) × (X →ᵇ ℝ)) (t₀ : ℝ)
    (hQ : ∀ i, HasDerivAt (fun t => Q t i) (DQ i) t₀)
    (hw : HasDerivAt w dw t₀)
    (hzero : ∀ᶠ t in 𝓝 t₀, bcfFiniteMoment I (Q t) (w t)=0) :
    ∀ i, I (Q t₀ i*(dw.1+dw.2)) = -I (DQ i*((w t₀).1+(w t₀).2)) := by
  have hd := hasDerivAt_bcfFiniteMoment I Q w DQ dw t₀ hQ hw
  have hz : HasDerivAt (fun t => bcfFiniteMoment I (Q t) (w t)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ι → ℝ)).congr_of_eventuallyEq hzero
  have he := hd.unique hz
  intro i
  have hi := congrFun he i
  change I (DQ i*((w t₀).1+(w t₀).2)+Q t₀ i*(dw.1+dw.2))=0 at hi
  rw [map_add] at hi
  linarith

end RadialPower.NonlinearFixedPoint
