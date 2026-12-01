import ConstructedNondegenerateAugmentedKernel
import ConstructedNondegenerateBCFIsolation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open scoped Topology BoundedContinuousFunction
namespace RadialPower.Nondegenerate
open NonlinearFixedPoint
variable {S ι:Type*} [TopologicalSpace S] [CompactSpace S] [Fintype ι]
local notation "BCF" => S →ᵇ ℝ

def bcfCommonSource (G:BCF→L[ℝ]BCF) (Q:ι→BCF) : (ι→ℝ)→L[ℝ](BCF×BCF) :=
  (G.comp (bcfFiniteSource Q)).prod (G.comp (bcfFiniteSource Q))

/-- Exact block identity for the actual nonsymmetric augmented derivative. -/
theorem bcf_augmented_derivative_blocks (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:BCF→L[ℝ]BCF) (I:BCF→L[ℝ]ℝ) (Q:ι→BCF) (a w:BCF×BCF) (c:ι→ℝ) :
    bcfAugmentedDerivative p q hp hq G I Q a (w,c)=
      ((ContinuousLinearMap.id ℝ (BCF×BCF)-bcfDirichletCompactPart p q hp hq G a) w-
        bcfCommonSource G Q c,bcfFiniteMoment I Q w) := by
  apply Prod.ext
  · apply Prod.ext
    · change w.1-G (bcfPowerCoefficient p hp a.2*w.2+bcfFiniteSource Q c)=
        w.1-G (bcfPowerCoefficient p hp a.2*w.2)-G (bcfFiniteSource Q c)
      rw [map_add]
      abel
    · change w.2-G (bcfPowerCoefficient q hq a.1*w.1+bcfFiniteSource Q c)=
        w.2-G (bcfPowerCoefficient q hq a.1*w.1)-G (bcfFiniteSource Q c)
      rw [map_add]
      abel
  · rfl

/-- The augmented inverse, true tangent moments, and multiplier derivative
exclude the kernel of the literal nonsymmetric Dirichlet residual. -/
theorem bcf_original_kernel_zero_from_tangents (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:BCF→L[ℝ]BCF) (I:BCF→L[ℝ]ℝ) (Q:ι→BCF) (a:BCF×BCF)
    (e:((BCF×BCF)×(ι→ℝ))≃L[ℝ]((BCF×BCF)×(ι→ℝ)))
    (he:∀z,e z=bcfAugmentedDerivative p q hp hq G I Q a z)
    (T:(ι→ℝ)→L[ℝ](BCF×BCF)) (E D:(ι→ℝ)≃L[ℝ](ι→ℝ))
    (hE:∀t,bcfFiniteMoment I Q (T t)=E t)
    (hT:∀t,(ContinuousLinearMap.id ℝ (BCF×BCF)-bcfDirichletCompactPart p q hp hq G a) (T t)=
      bcfCommonSource G Q (D t)) :
    ∀w:BCF×BCF,w.1=G (bcfPowerCoefficient p hp a.2*w.2) →
      w.2=G (bcfPowerCoefficient q hq a.1*w.1) → w=0 := by
  let L:=ContinuousLinearMap.id ℝ (BCF×BCF)-bcfDirichletCompactPart p q hp hq G a
  have haug:∀w c,L w=bcfCommonSource G Q c → bcfFiniteMoment I Q w=0 → w=0 ∧ c=0:=by
    intro w c hw hm
    have hh:e (w,c)=0:=by
      rw [he,bcf_augmented_derivative_blocks]
      change (L w-bcfCommonSource G Q c,bcfFiniteMoment I Q w)=0
      rw [hw,sub_self,hm]
      rfl
    have hz:(w,c)=0:=e.injective (hh.trans e.map_zero.symm)
    exact ⟨congrArg Prod.fst hz,congrArg Prod.snd hz⟩
  intro w hu hv
  apply kernel_zero_of_augmented_inverse_and_tangents L (bcfCommonSource G Q)
    T (bcfFiniteMoment I Q) E D hE hT haug w
  apply Prod.ext
  · change w.1-G (bcfPowerCoefficient p hp a.2*w.2)=0
    exact sub_eq_zero.mpr hu
  · change w.2-G (bcfPowerCoefficient q hq a.1*w.1)=0
    exact sub_eq_zero.mpr hv

end RadialPower.Nondegenerate
