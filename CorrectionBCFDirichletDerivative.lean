import NonlinearBCFAugmentedDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

namespace RadialPower.TransportCorrection

open NonlinearFixedPoint Filter
open scoped Topology BoundedContinuousFunction BigOperators

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]

theorem hasDerivAt_bcfFiniteSource
    (Q : ℝ → ι → X →ᵇ ℝ) (c : ℝ → ι → ℝ)
    (DQ : ι → X →ᵇ ℝ) (dc : ι → ℝ) (t₀ : ℝ)
    (hQ : ∀ i, HasDerivAt (fun t => Q t i) (DQ i) t₀)
    (hc : ∀ i, HasDerivAt (fun t => c t i) (dc i) t₀) :
    HasDerivAt (fun t => bcfFiniteSource (Q t) (c t))
      (bcfFiniteSource (Q t₀) dc + bcfFiniteSource DQ (c t₀)) t₀ := by
  have hs :
      HasDerivAt (fun t => ∑ i, c t i • Q t i)
        (∑ i, (dc i • Q t₀ i + c t₀ i • DQ i)) t₀ := by
    convert! (HasDerivAt.sum (u := Finset.univ)
      (fun i _ => (hc i).smul (hQ i))) using 1
    · funext t
      simp only [Finset.sum_apply, Pi.smul_apply']
    · apply Finset.sum_congr rfl
      intro i _
      exact add_comm _ _
  simpa only [bcfFiniteSource_apply, Finset.sum_add_distrib] using hs

variable [CompactSpace X]

theorem differentiated_bcf_dirichlet_equation
    (p : ℝ) (hp : 1 < p)
    (G : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))
    (a v : ℝ → X →ᵇ ℝ) (Q : ℝ → ι → X →ᵇ ℝ) (c : ℝ → ι → ℝ)
    (da dv : X →ᵇ ℝ) (DQ : ι → X →ᵇ ℝ) (dc : ι → ℝ) (t₀ : ℝ)
    (ha : HasDerivAt a da t₀) (hv : HasDerivAt v dv t₀)
    (hQ : ∀ i, HasDerivAt (fun t => Q t i) (DQ i) t₀)
    (hc : ∀ i, HasDerivAt (fun t => c t i) (dc i) t₀)
    (heq : ∀ᶠ t in 𝓝 t₀,
      a t = G (bcfPositivePower p hp (v t) + bcfFiniteSource (Q t) (c t))) :
    da = G (bcfPowerCoefficient p hp (v t₀) * dv +
      bcfFiniteSource (Q t₀) dc + bcfFiniteSource DQ (c t₀)) := by
  have hpow :
      HasDerivAt (fun t => bcfPositivePower p hp (v t))
        (bcfPowerCoefficient p hp (v t₀) * dv) t₀ := by
    convert!
      (hasFDerivAt_bcfComposition
        (fun t : ℝ => (max t 0) ^ p)
        (ProjectedLinear.max_rpow_contDiff_one hp)
        (v t₀)).comp_hasDerivAt t₀ hv using 1
  have hsource := hasDerivAt_bcfFiniteSource Q c DQ dc t₀ hQ hc
  have hright :
      HasDerivAt
        (fun t => G (bcfPositivePower p hp (v t) +
          bcfFiniteSource (Q t) (c t)))
        (G (bcfPowerCoefficient p hp (v t₀) * dv +
          bcfFiniteSource (Q t₀) dc + bcfFiniteSource DQ (c t₀))) t₀ := by
    convert! G.hasFDerivAt.comp_hasDerivAt t₀ (hpow.add hsource) using 1
    simp only [add_assoc]
  exact ha.unique (hright.congr_of_eventuallyEq heq)

end RadialPower.TransportCorrection
