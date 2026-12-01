import LinearLocalParticular
import LinearWeakHarmonicRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine Sobolev weak gradient moves one derivative onto the smooth
compact test, with all products actually integrable. -/
theorem weak_witness_laplacian_distribution {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u φ : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω,⟪w.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ) =
      -(∫ x in Ω,u x*Laplacian.laplacian φ x) := by
  let D (i : Fin 2) (x : E) := fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hD (i : Fin 2) : ContDiff ℝ ∞ (D i) :=
    (hφ.1.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have hDc (i : Fin 2) : HasCompactSupport (D i) := hφ.2.1.fderiv_apply ℝ _
  have hDs (i : Fin 2) : tsupport (D i) ⊆ Ω :=
    (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := φ) _).trans hφ.2.2
  have hiL (i : Fin 2) : IntegrableOn (fun x => w.weakGrad x i*D i x) Ω :=
    (w.weakGrad_component_memLp i).integrable_mul
      (continuous_memLp_two_bounded hΩ hb (hD i).continuous)
  have hiR (i : Fin 2) : IntegrableOn
      (fun x => u x*fderiv ℝ (D i) x (EuclideanSpace.single i 1)) Ω :=
    w.memLp.integrable_mul (continuous_memLp_two_bounded hΩ hb
      (((hD i).continuous_fderiv (by simp)).clm_apply continuous_const))
  have he (i : Fin 2) := w.isWeakGrad i (D i) (hD i) (hDc i) (hDs i)
  calc
    _ = ∫ x in Ω,∑ i : Fin 2,w.weakGrad x i*D i x := by
      apply integral_congr_ae
      filter_upwards with x
      simp [DeGiorgi.smoothGradField,PiLp.inner_apply,RCLike.inner_apply,D,mul_comm]
    _ = ∑ i : Fin 2,∫ x in Ω,w.weakGrad x i*D i x := integral_finsetSum _ (fun i _ => hiL i)
    _ = -(∑ i : Fin 2,∫ x in Ω,u x*fderiv ℝ (D i) x (EuclideanSpace.single i 1)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      linarith [he i]
    _ = -(∫ x in Ω,∑ i : Fin 2,u x*fderiv ℝ (D i) x (EuclideanSpace.single i 1)) := by
      rw [integral_finsetSum _ (fun i _ => hiR i)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [laplacian_eq_coordinate_sum
        ((hφ.1.of_le (by norm_cast : (2 : ℕ∞ω)≤∞)).contDiffAt)]
      simp only [Finset.mul_sum,D]

/-- The actual all-H01 Poisson equation gives its distributional Laplacian;
no classical regularity of the unknown is assumed. -/
theorem isH01Poisson_distribution {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f u : E → ℝ} (hu : IsH01Poisson Ω f u)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω,u x*Laplacian.laplacian φ x) = -(∫ x in Ω,f x*φ x) := by
  let w := hu.1.1.someWitness
  have he := (hu.2 w φ (DeGiorgi.smoothTest_memH01 hΩ hφ)
    (DeGiorgi.smoothTestWitness hΩ hφ)).2
  have hw := weak_witness_laplacian_distribution hΩ hb w hφ
  change (∫ x in Ω,⟪w.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ) =
    ∫ x in Ω,f x*φ x at he
  linarith [he]

end RadialPower.ProjectedLinear
