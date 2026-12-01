import Mathlib

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace PlanarMatching.Implicit

theorem implicit_derivative_small
    {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X × Z → Z) (w : X → Z) (x0 : X) (ε : ℝ)
    (hF : DifferentiableAt ℝ F (x0, w x0))
    (hw : DifferentiableAt ℝ w x0)
    (hfix : ∀ᶠ x in nhds x0, F (x, w x) = w x)
    (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2)
    (hD : ‖fderiv ℝ F (x0, w x0)‖ ≤ ε) :
    ‖fderiv ℝ w x0‖ ≤ 2 * ε := by
  let D : X →L[ℝ] Z := fderiv ℝ w x0
  let A : (X × Z) →L[ℝ] Z := fderiv ℝ F (x0, w x0)
  let G : X →L[ℝ] (X × Z) := (ContinuousLinearMap.id ℝ X).prod D
  have hgraph : HasFDerivAt (fun x : X => (x, w x)) G x0 :=
    (hasFDerivAt_id x0).prodMk hw.hasFDerivAt
  have hcomp : HasFDerivAt (fun x : X => F (x, w x)) (A.comp G) x0 :=
    hF.hasFDerivAt.comp x0 hgraph
  have heq : w =ᶠ[nhds x0] (fun x : X => F (x, w x)) :=
    hfix.mono (fun _ hx => hx.symm)
  have hwderiv : HasFDerivAt w (A.comp G) x0 :=
    hcomp.congr_of_eventuallyEq heq
  have hidentity : D = A.comp G := hwderiv.fderiv
  have hG : ‖G‖ ≤ 1 + ‖D‖ := by
    apply ContinuousLinearMap.opNorm_le_bound
    · positivity
    · intro v
      change ‖(v, D v)‖ ≤ (1 + ‖D‖) * ‖v‖
      simp only [Prod.norm_def]
      apply max_le
      · nlinarith [norm_nonneg D, norm_nonneg v]
      · calc
          ‖D v‖ ≤ ‖D‖ * ‖v‖ := D.le_opNorm v
          _ ≤ (1 + ‖D‖) * ‖v‖ := by
            nlinarith [norm_nonneg v]
  have hbound : ‖D‖ ≤ ε * (1 + ‖D‖) := by
    calc
      ‖D‖ = ‖A.comp G‖ := congrArg norm hidentity
      _ ≤ ‖A‖ * ‖G‖ := ContinuousLinearMap.opNorm_comp_le A G
      _ ≤ ε * (1 + ‖D‖) :=
        mul_le_mul hD hG (norm_nonneg G) hε0
  have habsorb : ε * ‖D‖ ≤ (1 / 2 : ℝ) * ‖D‖ :=
    mul_le_mul_of_nonneg_right hε (norm_nonneg D)
  change ‖D‖ ≤ 2 * ε
  nlinarith

end PlanarMatching.Implicit
