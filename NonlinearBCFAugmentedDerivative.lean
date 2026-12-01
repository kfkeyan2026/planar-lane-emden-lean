import NonlinearBCFAugmentedMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open scoped Topology BoundedContinuousFunction

namespace RadialPower.NonlinearFixedPoint
variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype ι]

def bcfAugmentedDerivative (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (I : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (Q : ι → X →ᵇ ℝ) (a : (X →ᵇ ℝ) × (X →ᵇ ℝ)) :
    (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) →L[ℝ]
      (((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) :=
  let F := ContinuousLinearMap.fst ℝ ((X →ᵇ ℝ) × (X →ᵇ ℝ)) (ι → ℝ)
  let U := (ContinuousLinearMap.fst ℝ (X →ᵇ ℝ) (X →ᵇ ℝ)).comp F
  let V := (ContinuousLinearMap.snd ℝ (X →ᵇ ℝ) (X →ᵇ ℝ)).comp F
  let C := (bcfFiniteSource Q).comp (ContinuousLinearMap.snd ℝ _ (ι → ℝ))
  let A := ContinuousLinearMap.mul ℝ (X →ᵇ ℝ) (bcfPowerCoefficient p hp a.2)
  let D := ContinuousLinearMap.mul ℝ (X →ᵇ ℝ) (bcfPowerCoefficient q hq a.1)
  ((U-G.comp (A.comp V+C)).prod (V-G.comp (D.comp U+C))).prod
    ((bcfFiniteMoment I Q).comp F)

theorem hasFDerivAt_bcfAugmentedMap (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (I : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (B : (X →ᵇ ℝ) × (X →ᵇ ℝ)) (Q : ι → X →ᵇ ℝ)
    (z : ((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) :
    HasFDerivAt (bcfAugmentedMap p q hp hq G I B Q)
      (bcfAugmentedDerivative p q hp hq G I Q z.1) z := by
  have hf : HasFDerivAt
      (fun t : ((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ) => t.1)
      (ContinuousLinearMap.fst ℝ _ _) z := hasFDerivAt_fst
  have hu := hf.fst
  have hv := hf.snd
  have hc := ((bcfFiniteSource Q).comp (ContinuousLinearMap.snd ℝ
    ((X →ᵇ ℝ) × (X →ᵇ ℝ)) (ι → ℝ))).hasFDerivAt (x := z)
  have hpw := (hasFDerivAt_bcfComposition (fun t : ℝ => (max t 0)^p)
    (ProjectedLinear.max_rpow_contDiff_one hp) z.1.2).comp z hv
  have hqw := (hasFDerivAt_bcfComposition (fun t : ℝ => (max t 0)^q)
    (ProjectedLinear.max_rpow_contDiff_one hq) z.1.1).comp z hu
  have hU := hu.sub (G.hasFDerivAt.comp z (hpw.add hc))
  have hV := hv.sub (G.hasFDerivAt.comp z (hqw.add hc))
  have hM := (bcfFiniteMoment I Q).hasFDerivAt.comp z (hf.sub_const B)
  exact (hU.prodMk hV).prodMk hM

theorem bcfAugmentedDerivative_apply (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (I : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (Q : ι → X →ᵇ ℝ) (a : (X →ᵇ ℝ) × (X →ᵇ ℝ))
    (h : ((X →ᵇ ℝ) × (X →ᵇ ℝ)) × (ι → ℝ)) :
    bcfAugmentedDerivative p q hp hq G I Q a h =
      ((h.1.1-G (bcfPowerCoefficient p hp a.2*h.1.2+bcfFiniteSource Q h.2),
        h.1.2-G (bcfPowerCoefficient q hq a.1*h.1.1+bcfFiniteSource Q h.2)),
        bcfFiniteMoment I Q h.1) := rfl

end RadialPower.NonlinearFixedPoint
