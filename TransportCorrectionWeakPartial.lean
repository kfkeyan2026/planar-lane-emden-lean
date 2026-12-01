import TransportCorrectionMomentIBP
import LinearWeakPoissonDistribution

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators

namespace RadialPower.TransportCorrection

open Residual.Spatial ProjectedLinear ProjectionWeak SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem smooth_test_laplacian_C1 {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ 1 (Laplacian.laplacian φ) := by
  have hD (j : Fin 2) :
      ContDiff ℝ ∞
        (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDD (j : Fin 2) :
      ContDiff ℝ ∞
        (fun x =>
          fderiv ℝ
            (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
            x (EuclideanSpace.single j 1)) :=
    ((hD j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hsum :
      ContDiff ℝ 1
        (fun x => ∑ j : Fin 2,
          fderiv ℝ
            (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
            x (EuclideanSpace.single j 1)) := by
    apply ContDiff.sum
    intro j _
    exact (hDD j).of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)
  have heq :
      Laplacian.laplacian φ =
        (fun x => ∑ j : Fin 2,
          fderiv ℝ
            (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
            x (EuclideanSpace.single j 1)) := by
    funext x
    exact ProjectionWeak.laplacian_eq_coordinate_sum
      ((hφ.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞)).contDiffAt)
  rw [heq]
  exact hsum

theorem weak_partial_poisson_distribution {Ω : Set E} (hΩ : IsOpen Ω)
    {u F : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hF : ContDiffOn ℝ 1 F Ω)
    (hp : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, u x * Laplacian.laplacian φ x) =
        -(∫ x in Ω, F x * φ x))
    (i : Fin 2) {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, classicalPartial u i x * Laplacian.laplacian φ x) =
      -(∫ x in Ω, classicalPartial F i x * φ x) := by
  have hD : ContDiff ℝ ∞ (classicalPartial φ i) := by
    unfold classicalPartial
    exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDtest : DeGiorgi.IsSmoothTestOn Ω (classicalPartial φ i) := by
    refine ⟨hD, ?_, ?_⟩
    · unfold classicalPartial
      exact hφ.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    · unfold classicalPartial
      exact
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans
          hφ.2.2
  have hLapSupport :
      tsupport (Laplacian.laplacian φ) ⊆ tsupport φ :=
    DifferentialGeometry.Analysis.tsupport_laplacian_subset φ
  have hLapCompact : HasCompactSupport (Laplacian.laplacian φ) :=
    hφ.2.1.isCompact.of_isClosed_subset
      (isClosed_tsupport _) hLapSupport
  have hLapSubset : tsupport (Laplacian.laplacian φ) ⊆ Ω :=
    hLapSupport.trans hφ.2.2
  have hcomm :
      classicalPartial (Laplacian.laplacian φ) i =
        Laplacian.laplacian (classicalPartial φ i) := by
    funext x
    unfold classicalPartial
    exact
      (((hφ.1.of_le
        (by norm_cast : (3 : ℕ∞ω) ≤ ∞)).contDiffAt).laplacian_fderiv_apply
          (EuclideanSpace.single i 1)).symm
  have hIBPu :
      (∫ x in Ω, Laplacian.laplacian φ x * classicalPartial u i x) =
        -(∫ x in Ω, classicalPartial (Laplacian.laplacian φ) i x * u x) := by
    simpa [classicalPartial] using
      (compact_transport_moment_ibp hΩ
        (Q := Laplacian.laplacian φ) (ζ := fun _ : E => (1 : ℝ))
        (u := u) (smooth_test_laplacian_C1 hφ.1)
        hLapCompact hLapSubset contDiff_const hu i)
  have hIBPF :
      (∫ x in Ω, φ x * classicalPartial F i x) =
        -(∫ x in Ω, classicalPartial φ i x * F x) := by
    simpa [classicalPartial] using
      (compact_transport_moment_ibp hΩ
        (Q := φ) (ζ := fun _ : E => (1 : ℝ)) (u := F)
        (hφ.1.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
        hφ.2.1 hφ.2.2 contDiff_const hF i)
  have hA :
      (∫ x in Ω, classicalPartial u i x * Laplacian.laplacian φ x) =
        -(∫ x in Ω, u x * classicalPartial (Laplacian.laplacian φ) i x) := by
    simpa only [mul_comm] using hIBPu
  have hB :
      (∫ x in Ω, classicalPartial F i x * φ x) =
        -(∫ x in Ω, F x * classicalPartial φ i x) := by
    simpa only [mul_comm] using hIBPF
  calc
    (∫ x in Ω, classicalPartial u i x * Laplacian.laplacian φ x) =
        -(∫ x in Ω, u x *
          Laplacian.laplacian (classicalPartial φ i) x) := by
            rw [hA, hcomm]
    _ = (∫ x in Ω, F x * classicalPartial φ i x) := by
      rw [hp (classicalPartial φ i) hDtest]
      ring
    _ = -(∫ x in Ω, classicalPartial F i x * φ x) := by
      rw [hB]
      ring

theorem isH01Poisson_partial_distribution {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u F : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hF : ContDiffOn ℝ 1 F Ω)
    (hp : IsH01Poisson Ω F u) (i : Fin 2) {φ : E → ℝ}
    (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, classicalPartial u i x * Laplacian.laplacian φ x) =
      -(∫ x in Ω, classicalPartial F i x * φ x) := by
  exact weak_partial_poisson_distribution hΩ hu hF
    (fun _ ht => isH01Poisson_distribution hΩ hb hp ht) i hφ

end RadialPower.TransportCorrection
