import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Topology ContDiff

namespace PlanarPDE.AllPathSourceRobin

private theorem closedEmbedding_horizontal (y : ℝ) :
    IsClosedEmbedding (fun x : ℝ => (x, y)) := by
  refine {
    toIsEmbedding := isEmbedding_prodMkLeft y
    isClosed_range := ?_
  }
  have hr : Set.range (fun x : ℝ => (x, y)) =
      (Set.univ : Set ℝ) ×ˢ {y} := by
    ext z
    rcases z with ⟨a, b⟩
    simp [eq_comm]
  rw [hr]
  exact isClosed_univ.prod isClosed_singleton

private theorem closedEmbedding_vertical (x : ℝ) :
    IsClosedEmbedding (fun y : ℝ => (x, y)) := by
  refine {
    toIsEmbedding := isEmbedding_prodMkRight x
    isClosed_range := ?_
  }
  have hr : Set.range (fun y : ℝ => (x, y)) =
      ({x} : Set ℝ) ×ˢ Set.univ := by
    ext z
    rcases z with ⟨a, b⟩
    simp [eq_comm]
  rw [hr]
  exact isClosed_singleton.prod isClosed_univ

theorem compact_halfPlane_gauss {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hcF : HasCompactSupport F) (hcG : HasCompactSupport G) :
    (∫ z in (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ),
      fderiv ℝ F z (1, 0) + fderiv ℝ G z (0, 1)) =
      -∫ x : ℝ, G (x, 0) := by
  let P : ℝ × ℝ → ℝ := fun z => fderiv ℝ F z (1, 0)
  let Q : ℝ × ℝ → ℝ := fun z => fderiv ℝ G z (0, 1)

  have hPc : Continuous P :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hQc : Continuous Q :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcP : HasCompactSupport P := hcF.fderiv_apply ℝ (1, 0)
  have hcQ : HasCompactSupport Q := hcG.fderiv_apply ℝ (0, 1)

  have hPi : Integrable P (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using
      hPc.integrable_of_hasCompactSupport hcP
  have hQi : Integrable Q (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using
      hQc.integrable_of_hasCompactSupport hcQ

  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)

  have hfull : ∀ y : ℝ, (∫ x : ℝ, P (x, y)) = 0 := by
    intro y
    have he : IsClosedEmbedding (fun x : ℝ => (x, y)) :=
      closedEmbedding_horizontal y
    have hfc : Continuous (fun x : ℝ => F (x, y)) :=
      hF.continuous.comp (continuous_id.prodMk continuous_const)
    have hpc : Continuous (fun x : ℝ => P (x, y)) :=
      hPc.comp (continuous_id.prodMk continuous_const)
    have hfs : HasCompactSupport (fun x : ℝ => F (x, y)) :=
      hcF.comp_isClosedEmbedding he
    have hps : HasCompactSupport (fun x : ℝ => P (x, y)) :=
      hcP.comp_isClosedEmbedding he
    have hd : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ => F (t, y)) (P (x, y)) x := by
      intro x
      convert! (hFd (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)) using 1
    exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
      hd (hpc.integrable_of_hasCompactSupport hps)
      (hfc.integrable_of_hasCompactSupport hfs)

  have hhalf : ∀ x : ℝ,
      (∫ y in Set.Ioi (0 : ℝ), Q (x, y)) = -G (x, 0) := by
    intro x
    have hslice : ContDiff ℝ 1 (fun y : ℝ => G (x, y)) :=
      hG.comp (contDiff_const.prodMk contDiff_id)
    have hsupport : HasCompactSupport (fun y : ℝ => G (x, y)) :=
      hcG.comp_isClosedEmbedding (closedEmbedding_vertical x)
    have hd : ∀ y : ℝ,
        HasDerivAt (fun t : ℝ => G (x, t)) (Q (x, y)) y := by
      intro y
      convert! (hGd (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)) using 1
    have heq : (fun y : ℝ => Q (x, y)) =
        deriv (fun y : ℝ => G (x, y)) := by
      funext y
      exact (hd y).deriv.symm
    rw [heq]
    exact HasCompactSupport.integral_Ioi_deriv_eq hslice hsupport 0

  have hPzero :
      (∫ z in (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ),
        P z ∂(volume.prod volume)) = 0 := by
    calc
      (∫ z in (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ),
          P z ∂(volume.prod volume)) =
          ∫ z in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
            P z.swap ∂(volume.prod volume) :=
        (MeasureTheory.setIntegral_prod_swap
          (Set.univ : Set ℝ) (Set.Ioi (0 : ℝ)) P).symm
      _ = ∫ y in Set.Ioi (0 : ℝ),
          ∫ x in (Set.univ : Set ℝ), P (x, y) :=
        MeasureTheory.setIntegral_prod
          (fun z : ℝ × ℝ => P z.swap) hPi.swap.integrableOn
      _ = 0 := by
        simp only [setIntegral_univ, hfull, integral_zero]

  have hQboundary :
      (∫ z in (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Q z ∂(volume.prod volume)) = -∫ x : ℝ, G (x, 0) := by
    calc
      (∫ z in (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ),
          Q z ∂(volume.prod volume)) =
          ∫ x in (Set.univ : Set ℝ),
            ∫ y in Set.Ioi (0 : ℝ), Q (x, y) :=
        MeasureTheory.setIntegral_prod Q hQi.integrableOn
      _ = ∫ x : ℝ, -G (x, 0) := by
        simp only [setIntegral_univ, hhalf]
      _ = -∫ x : ℝ, G (x, 0) := integral_neg _

  change
    (∫ z in (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ), P z + Q z) =
      -∫ x : ℝ, G (x, 0)
  rw [Measure.volume_eq_prod]
  rw [integral_add hPi.integrableOn hQi.integrableOn,
    hPzero, hQboundary, zero_add]

end PlanarPDE.AllPathSourceRobin
