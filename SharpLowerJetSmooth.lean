import SharpLocalizedLowerSource
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

namespace RadialPower.SharpSchauder

open ProjectionBoundaryGeometry Set
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

lemma graphCutoffCoefficient_contDiff_two
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    {η : E → ℝ} (hη : ContDiff ℝ 3 η) (i : Fin 2) :
    ContDiff ℝ 2 (graphCutoffCoefficient χ η i) := by
  have ha : ContDiff ℝ 2 (fun x : E => deriv χ (x 0)) :=
    hχ.deriv'.comp (by fun_prop)
  have hfield : ContDiff ℝ 2
      (fun x : E => graphCoefficientField χ x) := by
    simpa only [graphCoefficientField, graphCoefficientCLM, Pi.smul_apply'] using
      (contDiff_const.sub (ha.smul contDiff_const)).add
        ((ha.pow 2).smul contDiff_const)
  have hgrad : ContDiff ℝ 2 (DeGiorgi.smoothGradField η) := by
    unfold DeGiorgi.smoothGradField
    apply (contDiff_piLp 2).mpr
    intro j
    exact (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact (contDiff_piLp 2).mp (hfield.clm_apply hgrad) i

theorem graphLowerJet_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    {η : E → ℝ} (hη : ContDiff ℝ 3 η) :
    ContDiff ℝ 1 (fun q : E × ℝ × (E →L[ℝ] ℝ) =>
      graphLowerJet χ η q.1 q.2.1 q.2.2) := by
  have hx : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) => q.1) := by
    fun_prop
  have ha : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) => q.2.1) := by
    fun_prop
  have hL : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) => q.2.2) := by
    fun_prop
  have hc (i : Fin 2) : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) =>
        graphCutoffCoefficient χ η i q.1) :=
    ((graphCutoffCoefficient_contDiff_two hχ hη i).of_le
      (by norm_num)).comp hx
  have hd (i : Fin 2) : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) =>
        fderiv ℝ (graphCutoffCoefficient χ η i) q.1
          (EuclideanSpace.single i 1)) :=
    (((graphCutoffCoefficient_contDiff_two hχ hη i).fderiv_right
      (by norm_num)).comp hx).clm_apply contDiff_const
  have hl (i : Fin 2) : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) =>
        q.2.2 (EuclideanSpace.single i 1)) :=
    hL.clm_apply contDiff_const
  have he : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) => η q.1) :=
    (hη.of_le (by norm_num)).comp hx
  have hed : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) =>
        fderiv ℝ η q.1 (EuclideanSpace.single 1 1)) :=
    (((hη.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 3 by norm_num)).comp
      hx).clm_apply contDiff_const)
  have hχdd : ContDiff ℝ 1
      (fun q : E × ℝ × (E →L[ℝ] ℝ) =>
        deriv (deriv χ) (q.1 0)) :=
    hχ.deriv'.deriv'.comp (by fun_prop)
  simp only [graphLowerJet, Fin.sum_univ_two]
  exact
    ((contDiff_const.mul
      (((hc 0).mul (hl 0)).add ((hc 1).mul (hl 1)))).sub
      (ha.mul ((hd 0).add (hd 1)))).sub
      (hχdd.mul ((he.mul (hl 1)).add (ha.mul hed)))

end RadialPower.SharpSchauder
