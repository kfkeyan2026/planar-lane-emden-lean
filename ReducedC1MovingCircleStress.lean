import ReducedC1StressCalculus
import ReducedC1CompactIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine differentiation of the parametrized circle stress. The fixed
normal and arclength factor contribute no derivative. Compactness of the
angle interval supplies the domination used to differentiate the integral. -/
theorem circleStress_integral_hasDerivAt {U : Set ℝ} (hU : IsOpen U)
    {t₀ : ℝ} (ht : t₀ ∈ U) (R : ℝ) (A B DA DB : ℝ → ℝ → E)
    (hA : ContinuousOn (fun z : ℝ×ℝ => A z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi))
    (hB : ContinuousOn (fun z : ℝ×ℝ => B z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi))
    (hDA : ContinuousOn (fun z : ℝ×ℝ => DA z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi))
    (hDB : ContinuousOn (fun z : ℝ×ℝ => DB z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi))
    (hdA : ∀ t ∈ U,∀ θ ∈ Icc (-Real.pi) Real.pi,HasDerivAt (fun s => A s θ) (DA t θ) t)
    (hdB : ∀ t ∈ U,∀ θ ∈ Icc (-Real.pi) Real.pi,HasDerivAt (fun s => B s θ) (DB t θ) t) :
    HasDerivAt (fun t => R • ∫ θ in -Real.pi..Real.pi,
      crossStress (A t θ) (B t θ) (circleNormal θ))
      (circleStressFirstVariation R (A t₀) (B t₀) (DA t₀) (DB t₀)) t₀ := by
  have hn : ContinuousOn (fun z : ℝ×ℝ => circleNormal z.2) (U ×ˢ Icc (-Real.pi) Real.pi) :=
    (circleNormal_continuous.comp continuous_snd).continuousOn
  have hcross (F G : ℝ → ℝ → E)
      (hF : ContinuousOn (fun z : ℝ×ℝ => F z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi))
      (hG : ContinuousOn (fun z : ℝ×ℝ => G z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi)) :
      ContinuousOn (fun z : ℝ×ℝ => crossStress (F z.1 z.2) (G z.1 z.2) (circleNormal z.2))
        (U ×ˢ Icc (-Real.pi) Real.pi) := by
    unfold crossStress
    exact (((hG.inner (𝕜:=ℝ) hn).smul hF).add ((hF.inner (𝕜:=ℝ) hn).smul hG)).sub
      ((hF.inner (𝕜:=ℝ) hG).smul hn)
  have hd := ReducedC1.compact_interval_parameter_hasDerivAt hU ht
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])
    (fun t θ => crossStress (A t θ) (B t θ) (circleNormal θ))
    (fun t θ => crossStressFirstVariation (A t θ) (B t θ) (DA t θ) (DB t θ) (circleNormal θ))
    (hcross A B hA hB) ((hcross DA B hDA hB).add (hcross A DB hA hDB))
    (fun t htU θ hθ => crossStress_hasDerivAt (hdA t htU θ hθ) (hdB t htU θ hθ) (circleNormal θ))
  exact hd.const_smul R

/-- The preceding derivative is that of the literal moving physical
circle functional, with no radius or normal variation hidden in it. -/
theorem moving_circleStressFlux_hasDerivAt {U : Set ℝ} (hU : IsOpen U)
    {t₀ : ℝ} (ht : t₀ ∈ U) (R : ℝ) (ξ : ℝ → E) (A B : ℝ → E → E)
    (DA DB : ℝ → ℝ → E)
    (hA : ContinuousOn (fun z : ℝ×ℝ => A z.1 (ξ z.1+R • circleNormal z.2))
      (U ×ˢ Icc (-Real.pi) Real.pi))
    (hB : ContinuousOn (fun z : ℝ×ℝ => B z.1 (ξ z.1+R • circleNormal z.2))
      (U ×ˢ Icc (-Real.pi) Real.pi))
    (hDA : ContinuousOn (fun z : ℝ×ℝ => DA z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi))
    (hDB : ContinuousOn (fun z : ℝ×ℝ => DB z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi))
    (hdA : ∀ t ∈ U,∀ θ ∈ Icc (-Real.pi) Real.pi,
      HasDerivAt (fun s => A s (ξ s+R • circleNormal θ)) (DA t θ) t)
    (hdB : ∀ t ∈ U,∀ θ ∈ Icc (-Real.pi) Real.pi,
      HasDerivAt (fun s => B s (ξ s+R • circleNormal θ)) (DB t θ) t) :
    HasDerivAt (fun t => circleStressFlux (ξ t) R (A t) (B t))
      (circleStressFirstVariation R (fun θ => A t₀ (ξ t₀+R • circleNormal θ))
        (fun θ => B t₀ (ξ t₀+R • circleNormal θ)) (DA t₀) (DB t₀)) t₀ :=
  circleStress_integral_hasDerivAt hU ht R
    (fun t θ => A t (ξ t+R • circleNormal θ))
    (fun t θ => B t (ξ t+R • circleNormal θ)) DA DB hA hB hDA hDB hdA hdB

end RadialPower.ReducedEquations
