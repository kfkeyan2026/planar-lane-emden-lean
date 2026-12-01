import LinearCompactH2Representatives
import ProjectionWeakPoisson
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {u : E → ℝ} (K : Set E)
  (w : DeGiorgi.MemW1pWitness 2 u univ)
  (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)

def compactH2NegativeLaplacian (x : E) : ℝ :=
  -(compactH2Second K w wd 0 0 x + compactH2Second K w wd 1 1 x)

theorem compactH2NegativeLaplacian_integrable (hK : IsCompact K) :
    Integrable (compactH2NegativeLaplacian K w wd) volume :=
  ((compactH2Second_integrable K w wd hK 0 0).add
    (compactH2Second_integrable K w wd hK 1 1)).neg

theorem compactH2NegativeLaplacian_memLp (hK : IsCompact K) :
    MemLp (compactH2NegativeLaplacian K w wd) 2 volume :=
  ((compactH2Second_memLp K w wd hK 0 0).add
    (compactH2Second_memLp K w wd hK 1 1)).neg

theorem compactH2_laplacian_distribution (hK : IsCompact K)
    (hu : ∀ x, x ∉ K → u x = 0) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, u x * Laplacian.laplacian φ x) =
      -(∫ x, compactH2NegativeLaplacian K w wd x * φ x) := by
  let D (i : Fin 2) (x : E) := fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hD (i : Fin 2) : ContDiff ℝ ∞ (D i) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDc (i : Fin 2) : HasCompactSupport (D i) := hc.fderiv_apply ℝ _
  have he (i : Fin 2) :
      (∫ x, u x * fderiv ℝ (D i) x (EuclideanSpace.single i 1)) =
        ∫ x, compactH2Second K w wd i i x * φ x := by
    have h1 := compactH2First_weak K w hK hu i (D i) (hD i) (hDc i) (subset_univ _)
    have h2 := compactH2Second_weak K w wd hK hu i i φ hφ hc (subset_univ _)
    simp only [Measure.restrict_univ] at h1 h2
    change (∫ x, compactH2First K w i x * D i x) =
      -(∫ x, compactH2Second K w wd i i x * φ x) at h2
    linarith
  have hu2 : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using w.memLp
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hDD (i : Fin 2) : ContDiff ℝ ∞
      (fun x => fderiv ℝ (D i) x (EuclideanSpace.single i 1)) :=
    ((hD i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDD2 (i : Fin 2) : MemLp
      (fun x => fderiv ℝ (D i) x (EuclideanSpace.single i 1)) 2 volume :=
    (hDD i).continuous.memLp_of_hasCompactSupport ((hDc i).fderiv_apply ℝ _)
  have hleft (i : Fin 2) : Integrable
      (fun x => u x * fderiv ℝ (D i) x (EuclideanSpace.single i 1)) volume :=
    hu2.integrable_mul (hDD2 i)
  have hright (i : Fin 2) : Integrable (fun x => compactH2Second K w wd i i x * φ x) volume :=
    (compactH2Second_memLp K w wd hK i i).integrable_mul hφ2
  simp_rw [laplacian_eq_coordinate_sum ((hφ.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞)).contDiffAt),
    Fin.sum_univ_two, mul_add]
  rw [integral_add (hleft 0) (hleft 1), he 0, he 1]
  simp only [compactH2NegativeLaplacian, neg_mul, add_mul, integral_neg,
    integral_add (hright 0) (hright 1), neg_neg]

/-- The actual weak Poisson source is identified with the negative trace of
the constructed genuine Hessian. No Hessian/source identity is assumed. -/
theorem compactH2_poisson_source_ae (hK : IsCompact K)
    (hu : ∀ x, x ∉ K → u x = 0) {f : E → ℝ}
    (hf : LocallyIntegrable f volume)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, f x * φ x)) :
    f =ᵐ[volume] compactH2NegativeLaplacian K w wd := by
  apply ae_eq_of_integral_contDiff_smul_eq hf
    (compactH2NegativeLaplacian_integrable K w wd hK).locallyIntegrable
  intro φ hφ hc
  have h1 := hp φ hφ hc
  have h2 := compactH2_laplacian_distribution K w wd hK hu hφ hc
  have hh := neg_inj.mp (h1.symm.trans h2)
  simpa only [smul_eq_mul, mul_comm] using hh

end RadialPower.ProjectedLinear
