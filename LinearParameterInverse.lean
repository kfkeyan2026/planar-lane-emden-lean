import LinearBorderedFredholm
import Mathlib.Analysis.Normed.Ring.Units

set_option autoImplicit false

noncomputable section

namespace RadialPower.ProjectedLinear

variable {X T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace T]

theorem compact_resolvent_isUnit (K : X →L[ℝ] X)
    (hK : IsCompactOperator K) (hk : ∀ x, K x = x → x = 0) :
    IsUnit (1 - K : X →L[ℝ] X) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  change Function.Bijective (fun x : X => x - K x)
  exact compact_fixed_point_inverse K hK hk

theorem compact_resolvent_solves (K : X →L[ℝ] X)
    (hK : IsCompactOperator K) (hk : ∀ x, K x = x → x = 0)
    (y : X) :
    (1 - K) (Ring.inverse (1 - K) y) = y ∧
      (∀ x, (1 - K) x = y → x = Ring.inverse (1 - K) y) := by
  have hu : IsUnit (1 - K : X →L[ℝ] X) :=
    compact_resolvent_isUnit K hK hk
  have hs := congrArg (fun A : X →L[ℝ] X => A y)
    (Ring.mul_inverse_cancel (1 - K) hu)
  change (1 - K) (Ring.inverse (1 - K) y) = y at hs
  refine ⟨hs, ?_⟩
  intro x hx
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    (hx.trans hs.symm)

theorem compact_resolvent_continuousAt
    {K : T → X →L[ℝ] X} {t : T}
    (hK : ContinuousAt K t) (hc : IsCompactOperator (K t))
    (hk : ∀ x, K t x = x → x = 0) :
    ContinuousAt (fun s => Ring.inverse (1 - K s)) t := by
  have hu : IsUnit (1 - K t : X →L[ℝ] X) :=
    compact_resolvent_isUnit (K t) hc hk
  obtain ⟨u, hu⟩ := hu
  have hi : ContinuousAt Ring.inverse (1 - K t : X →L[ℝ] X) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hs : ContinuousAt (fun s : T => (1 : X →L[ℝ] X) - K s) t :=
    continuousAt_const.sub hK
  exact ContinuousAt.comp
    (f := fun s : T => (1 : X →L[ℝ] X) - K s) (x := t) hi hs

theorem compact_solution_continuousAt
    {K : T → X →L[ℝ] X} {f : T → X} {t : T}
    (hK : ContinuousAt K t) (hf : ContinuousAt f t)
    (hc : IsCompactOperator (K t))
    (hk : ∀ x, K t x = x → x = 0) :
    ContinuousAt (fun s => Ring.inverse (1 - K s) (f s)) t := by
  exact (compact_resolvent_continuousAt hK hc hk).clm_apply hf

end RadialPower.ProjectedLinear
