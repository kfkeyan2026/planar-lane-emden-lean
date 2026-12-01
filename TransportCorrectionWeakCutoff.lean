import TransportCorrectionMomentIBP
import LinearWeakPoissonDistribution
import ReducedGradientNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators

namespace RadialPower.TransportCorrection

open Residual.Spatial ProjectedLinear ProjectionWeak SignedGreen ReducedEquations

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem partial_smooth {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : Fin 2) :
    ContDiff ℝ ∞ (classicalPartial f j) := by
  unfold classicalPartial
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partial_continuousOn {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (j : Fin 2) :
    ContinuousOn (classicalPartial f j) Ω := by
  intro x hx
  unfold classicalPartial
  exact
    (((hf.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).continuousWithinAt

private theorem directional_coordinate_sum (f ζ : E → ℝ) (x : E) :
    fderiv ℝ f x (gradient ζ x) =
      ∑ j : Fin 2, classicalPartial f j x * classicalPartial ζ j x := by
  rw [← inner_gradient_left (𝕜 := ℝ) (f := f) (x := x)
    (y := gradient ζ x)]
  rw [← smoothGradField_eq_gradient f x, ← smoothGradField_eq_gradient ζ x]
  simp [PiLp.inner_apply, RCLike.inner_apply, DeGiorgi.smoothGradField,
    classicalPartial, mul_comm]

private theorem laplacian_coordinate_sum {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : E) :
    Laplacian.laplacian f x =
      ∑ j : Fin 2, classicalPartial (classicalPartial f j) j x := by
  have hf2 : ContDiff ℝ 2 f :=
    hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  unfold classicalPartial
  exact laplacian_eq_coordinate_sum hf2.contDiffAt

private theorem laplacian_continuous {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    Continuous (Laplacian.laplacian f) := by
  have heq : Laplacian.laplacian f =
      fun x => ∑ j : Fin 2, classicalPartial (classicalPartial f j) j x :=
    funext (laplacian_coordinate_sum hf)
  rw [heq]
  exact continuous_finsetSum _ fun j _ =>
    (partial_smooth (partial_smooth hf j) j).continuous

private theorem test_integrable {Ω : Set E} {f φ : E → ℝ}
    (hf : ContinuousOn f Ω) (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    Integrable (fun x => f x * φ x) (volume.restrict Ω) := by
  exact
    (SignedGreen.integrable_mul_compact_test
      hf hφ.1.continuous hφ.2.1 hφ.2.2).integrableOn

theorem weak_cutoff_poisson_distribution {Ω : Set E} (hΩ : IsOpen Ω)
    {v g ζ : E → ℝ} (hv : ContDiffOn ℝ 1 v Ω) (hg : ContinuousOn g Ω)
    (hζ : ContDiff ℝ ∞ ζ)
    (hP : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, v x * Laplacian.laplacian φ x) =
        -(∫ x in Ω, g x * φ x))
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, (ζ x * v x) * Laplacian.laplacian φ x) =
      -(∫ x in Ω, (ζ x * g x + cutoffCommutator ζ v x) * φ x) := by
  have hvc : ContinuousOn v Ω := hv.continuousOn
  have hζc : ContinuousOn ζ Ω := hζ.continuous.continuousOn
  have hpζ (j : Fin 2) :
      ContinuousOn (classicalPartial ζ j) Ω :=
    (partial_smooth hζ j).continuous.continuousOn
  have hpv (j : Fin 2) :
      ContinuousOn (classicalPartial v j) Ω :=
    partial_continuousOn hΩ hv j
  have hppζ (j : Fin 2) :
      ContinuousOn (classicalPartial (classicalPartial ζ j) j) Ω :=
    (partial_smooth (partial_smooth hζ j) j).continuous.continuousOn

  have iDvCoord (j : Fin 2) :
      Integrable
        (fun x => φ x * (classicalPartial ζ j x * classicalPartial v j x))
        (volume.restrict Ω) := by
    have hi := test_integrable ((hpζ j).mul (hpv j)) hφ
    exact hi.congr (Filter.Eventually.of_forall fun x => by
      dsimp only [Pi.mul_apply]
      ring)

  have iCrossCoord (j : Fin 2) :
      Integrable
        (fun x => v x * classicalPartial ζ j x * classicalPartial φ j x)
        (volume.restrict Ω) := by
    have hc : HasCompactSupport (classicalPartial φ j) := by
      unfold classicalPartial
      exact hφ.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
    have hs : tsupport (classicalPartial φ j) ⊆ Ω := by
      exact
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans hφ.2.2
    exact
      (SignedGreen.integrable_mul_compact_test
        (hvc.mul (hpζ j)) (partial_smooth hφ.1 j).continuous hc hs).integrableOn

  have iLapCoord (j : Fin 2) :
      Integrable
        (fun x => (v x * classicalPartial (classicalPartial ζ j) j x) * φ x)
        (volume.restrict Ω) :=
    test_integrable (hvc.mul (hppζ j)) hφ

  have iIBPCoord (j : Fin 2) :
      Integrable
        (fun x =>
          (classicalPartial ζ j x * classicalPartial φ j x +
            classicalPartial (classicalPartial ζ j) j x * φ x) * v x)
        (volume.restrict Ω) := by
    exact ((iCrossCoord j).add (iLapCoord j)).congr
      (Filter.Eventually.of_forall fun x => by
        dsimp only [Pi.add_apply]
        ring)

  have iDv :
      Integrable
        (fun x => fderiv ℝ v x (gradient ζ x) * φ x)
        (volume.restrict Ω) := by
    have hi :
        Integrable
          (fun x => ∑ j : Fin 2,
            φ x * (classicalPartial ζ j x * classicalPartial v j x))
          (volume.restrict Ω) :=
      integrable_finsetSum _ fun j _ => iDvCoord j
    exact hi.congr (Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [directional_coordinate_sum]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring)

  have iCross :
      Integrable
        (fun x => v x * fderiv ℝ φ x (gradient ζ x))
        (volume.restrict Ω) := by
    have hi :
        Integrable
          (fun x => ∑ j : Fin 2,
            v x * classicalPartial ζ j x * classicalPartial φ j x)
          (volume.restrict Ω) :=
      integrable_finsetSum _ fun j _ => iCrossCoord j
    exact hi.congr (Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [directional_coordinate_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring)

  have iLap :
      Integrable
        (fun x => (v x * Laplacian.laplacian ζ x) * φ x)
        (volume.restrict Ω) :=
    test_integrable (hvc.mul (laplacian_continuous hζ).continuousOn) hφ

  have hIBP :
      (∫ x in Ω, fderiv ℝ v x (gradient ζ x) * φ x) =
        -((∫ x in Ω, v x * fderiv ℝ φ x (gradient ζ x)) +
          (∫ x in Ω, (v x * Laplacian.laplacian ζ x) * φ x)) := by
    have hj (j : Fin 2) :
        (∫ x in Ω,
          φ x * (classicalPartial ζ j x * classicalPartial v j x)) =
          -(∫ x in Ω,
            (classicalPartial ζ j x * classicalPartial φ j x +
              classicalPartial (classicalPartial ζ j) j x * φ x) * v x) :=
      compact_transport_moment_ibp hΩ (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2
        ((partial_smooth hζ j).of_le (by simp)) hv j
    have hsum :
        (∫ x in Ω, ∑ j : Fin 2,
          φ x * (classicalPartial ζ j x * classicalPartial v j x)) =
          -(∫ x in Ω, ∑ j : Fin 2,
            (classicalPartial ζ j x * classicalPartial φ j x +
              classicalPartial (classicalPartial ζ j) j x * φ x) * v x) := by
      rw [integral_finsetSum _ (fun j _ => iDvCoord j),
        integral_finsetSum _ (fun j _ => iIBPCoord j)]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hj j
    have hleft :
        (∫ x in Ω, ∑ j : Fin 2,
          φ x * (classicalPartial ζ j x * classicalPartial v j x)) =
          (∫ x in Ω, fderiv ℝ v x (gradient ζ x) * φ x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [directional_coordinate_sum]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
    have hright :
        (∫ x in Ω, ∑ j : Fin 2,
          (classicalPartial ζ j x * classicalPartial φ j x +
            classicalPartial (classicalPartial ζ j) j x * φ x) * v x) =
          (∫ x in Ω,
            v x * fderiv ℝ φ x (gradient ζ x) +
              (v x * Laplacian.laplacian ζ x) * φ x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [directional_coordinate_sum, laplacian_coordinate_sum hζ]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
    have hadd :
        (∫ x in Ω,
          v x * fderiv ℝ φ x (gradient ζ x) +
            (v x * Laplacian.laplacian ζ x) * φ x) =
          (∫ x in Ω, v x * fderiv ℝ φ x (gradient ζ x)) +
            (∫ x in Ω, (v x * Laplacian.laplacian ζ x) * φ x) := by
      simpa only [Pi.add_apply] using integral_add iCross iLap
    rw [hleft, hright, hadd] at hsum
    exact hsum

  have hcLapφ : HasCompactSupport (Laplacian.laplacian φ) := by
    exact hφ.2.1.of_isClosed_subset
      (isClosed_tsupport _) (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ)
  have hsLapφ : tsupport (Laplacian.laplacian φ) ⊆ Ω :=
    (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ).trans hφ.2.2
  have iMain :
      Integrable
        (fun x => (ζ x * v x) * Laplacian.laplacian φ x)
        (volume.restrict Ω) :=
    (SignedGreen.integrable_mul_compact_test
      (hζc.mul hvc) (laplacian_continuous hφ.1) hcLapφ hsLapφ).integrableOn
  have iG :
      Integrable (fun x => (ζ x * g x) * φ x) (volume.restrict Ω) :=
    test_integrable (hζc.mul hg) hφ

  have hζφ : DeGiorgi.IsSmoothTestOn Ω (fun x => ζ x * φ x) := by
    refine ⟨hζ.mul hφ.1, hφ.2.1.mul_left, ?_⟩
    first
    | exact (tsupport_mul_subset_right ζ φ).trans hφ.2.2
    | exact tsupport_mul_subset_right.trans hφ.2.2

  have hζ2 : ContDiff ℝ 2 ζ :=
    hζ.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hφ2 : ContDiff ℝ 2 φ :=
    hφ.1.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hproduct (x : E) :
      Laplacian.laplacian (fun y => ζ y * φ y) x =
        ζ x * Laplacian.laplacian φ x +
          2 * fderiv ℝ φ x (gradient ζ x) +
          Laplacian.laplacian ζ x * φ x := by
    simpa only [smul_eq_mul] using
      ContDiffAt.laplacian_fun_smul hζ2.contDiffAt hφ2.contDiffAt

  have hOriginal :
      (∫ x in Ω, (ζ x * v x) * Laplacian.laplacian φ x) +
        2 * (∫ x in Ω, v x * fderiv ℝ φ x (gradient ζ x)) +
        (∫ x in Ω, (v x * Laplacian.laplacian ζ x) * φ x) =
        -(∫ x in Ω, (ζ x * g x) * φ x) := by
    have hp := hP (fun x => ζ x * φ x) hζφ
    have hl :
        (∫ x in Ω, v x * Laplacian.laplacian (fun y => ζ y * φ y) x) =
          (∫ x in Ω,
            ((ζ x * v x) * Laplacian.laplacian φ x +
              2 * (v x * fderiv ℝ φ x (gradient ζ x))) +
              (v x * Laplacian.laplacian ζ x) * φ x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [hproduct]
        ring
    have hr :
        (∫ x in Ω, g x * (ζ x * φ x)) =
          (∫ x in Ω, (ζ x * g x) * φ x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        ring
    have haddOuter :
        (∫ x in Ω,
          ((ζ x * v x) * Laplacian.laplacian φ x +
            2 * (v x * fderiv ℝ φ x (gradient ζ x))) +
            (v x * Laplacian.laplacian ζ x) * φ x) =
          (∫ x in Ω,
            (ζ x * v x) * Laplacian.laplacian φ x +
              2 * (v x * fderiv ℝ φ x (gradient ζ x))) +
            (∫ x in Ω, (v x * Laplacian.laplacian ζ x) * φ x) := by
      simpa only [Pi.add_apply, Pi.mul_apply] using
        integral_add (iMain.add (iCross.const_mul 2)) iLap
    have haddInner :
        (∫ x in Ω,
          (ζ x * v x) * Laplacian.laplacian φ x +
            2 * (v x * fderiv ℝ φ x (gradient ζ x))) =
          (∫ x in Ω, (ζ x * v x) * Laplacian.laplacian φ x) +
            (∫ x in Ω, 2 * (v x * fderiv ℝ φ x (gradient ζ x))) := by
      simpa only [Pi.add_apply, Pi.mul_apply] using
        integral_add iMain (iCross.const_mul 2)
    rw [hl, hr, haddOuter, haddInner, integral_const_mul] at hp
    exact hp

  have hTarget :
      (∫ x in Ω, (ζ x * g x + cutoffCommutator ζ v x) * φ x) =
        (∫ x in Ω, (ζ x * g x) * φ x) -
          2 * (∫ x in Ω, fderiv ℝ v x (gradient ζ x) * φ x) -
          (∫ x in Ω, (v x * Laplacian.laplacian ζ x) * φ x) := by
    have heq :
        (∫ x in Ω, (ζ x * g x + cutoffCommutator ζ v x) * φ x) =
          (∫ x in Ω,
            ((ζ x * g x) * φ x +
              (-2) * (fderiv ℝ v x (gradient ζ x) * φ x)) +
              (-1) * ((v x * Laplacian.laplacian ζ x) * φ x)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        unfold cutoffCommutator
        ring
    have haddOuter :
        (∫ x in Ω,
          ((ζ x * g x) * φ x +
            (-2) * (fderiv ℝ v x (gradient ζ x) * φ x)) +
            (-1) * ((v x * Laplacian.laplacian ζ x) * φ x)) =
          (∫ x in Ω,
            (ζ x * g x) * φ x +
              (-2) * (fderiv ℝ v x (gradient ζ x) * φ x)) +
            (∫ x in Ω,
              (-1) * ((v x * Laplacian.laplacian ζ x) * φ x)) := by
      simpa only [Pi.add_apply, Pi.mul_apply] using
        integral_add (iG.add (iDv.const_mul (-2))) (iLap.const_mul (-1))
    have haddInner :
        (∫ x in Ω,
          (ζ x * g x) * φ x +
            (-2) * (fderiv ℝ v x (gradient ζ x) * φ x)) =
          (∫ x in Ω, (ζ x * g x) * φ x) +
            (∫ x in Ω, (-2) * (fderiv ℝ v x (gradient ζ x) * φ x)) := by
      simpa only [Pi.add_apply, Pi.mul_apply] using
        integral_add iG (iDv.const_mul (-2))
    rw [heq, haddOuter, haddInner, integral_const_mul, integral_const_mul]
    ring

  rw [hTarget]
  linarith [hOriginal, hIBP]

end RadialPower.TransportCorrection
