import LinearLocalNewtonDecomposition
import LinearPlaneHarmonicJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual weak Poisson solutions acquire local C1 regularity and a gradient
bound from value and forcing bounds; no derivative regularity is assumed. -/
theorem weak_poisson_local_C1_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : E → ℝ), Continuous u →
      AEStronglyMeasurable f (volume.restrict (ball 0 R)) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂volume.restrict (ball 0 R), |f x| ≤ M) →
      (∀ x ∈ ball (0:E) R, |u x| ≤ M) →
      (∀ φ, DeGiorgi.IsSmoothTestOn (ball (0:E) R) φ →
        (∫ x in ball (0:E) R, u x * Laplacian.laplacian φ x) =
          -(∫ x in ball (0:E) R, f x * φ x)) →
      ∀ x ∈ closedBall (0:E) (R/4),
        ContDiffAt ℝ 1 u x ∧ |u x| + ‖fderiv ℝ u x‖ ≤ C*M := by
  obtain ⟨CN,hCN,hN⟩ := bounded_poisson_harmonic_decomposition hR
    (a := (1:ℝ)/2) (by norm_num) (by norm_num)
  obtain ⟨CH,hCH,hH⟩ := plane_harmonic_uniform_two_jet_bound hR
  let C : ℝ := 1+CN+CH*(CN+1)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro u f hu hf M hM hfb hub he
  obtain ⟨N,hNC,_,hNb,_,hHH,hHb⟩ := hN u f hu hf M hM hfb hub he
  let H : E → ℝ := fun x => u x-N x
  have hHJ := hH H ((CN+1)*M) (by positivity) hHH hHb
  intro x hx
  have hsmall : x ∈ ball (0:E) R := by
    have hn := mem_closedBall.mp hx
    apply mem_ball.mpr
    linarith
  have huc : ContDiffAt ℝ 1 u x := by
    have hh := ((hHJ x hx).1.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).add
      (hNC.contDiffAt (x := x))
    convert hh using 1
    ext y
    exact (sub_add_cancel (u y) (N y)).symm
  refine ⟨huc,?_⟩
  have hDe : fderiv ℝ u x = fderiv ℝ H x + fderiv ℝ N x := by
    change fderiv ℝ u x = fderiv ℝ (u-N) x + fderiv ℝ N x
    rw [fderiv_sub (huc.differentiableAt (by norm_num))
      (hNC.differentiable (by norm_num) x)]
    exact (sub_add_cancel _ _).symm
  have hHD : ‖fderiv ℝ H x‖ ≤ CH*((CN+1)*M) := by
    simpa only [norm_iteratedFDeriv_one] using (hHJ x hx).2 1 (by norm_num)
  rw [hDe]
  have hbN : ‖fderiv ℝ N x‖ ≤ CN*M :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hNb x)
  have hh := norm_add_le (fderiv ℝ H x) (fderiv ℝ N x)
  have hv := hub x hsmall
  dsimp [C]
  nlinarith only [hh,hv,hHD,hbN]

end RadialPower.TransportCorrection
