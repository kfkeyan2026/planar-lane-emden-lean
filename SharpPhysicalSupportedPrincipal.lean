import SharpPhysicalHolderCoefficient
import SharpOddDiskWeakJets
import LinearGraphOddEquation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set Filter Metric
open scoped NNReal Topology ContDiff

namespace RadialPower.SharpSchauder

open SignedGreen ProjectedLinear DifferentialGeometry.Analysis

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem supportedPrincipal_planeComplex_re (x : E) :
    (planeComplex x).re = x 0 := by
  change (Complex.orthonormalBasisOneI.repr.symm x).re = x 0
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

private theorem supportedPrincipal_planeComplex_im (x : E) :
    (planeComplex x).im = x 1 := by
  change (Complex.orthonormalBasisOneI.repr.symm x).im = x 1
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

private theorem supportedPrincipal_planeComplex_norm (x : E) :
    ‖planeComplex x‖ = ‖x‖ := by
  change ‖Complex.orthonormalBasisOneI.repr.symm x‖ = ‖x‖
  exact Complex.orthonormalBasisOneI.repr.symm.norm_map x

theorem physical_graph_supported_principal
    {α : ℝ≥0} (hα1 : α < 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχ0 : deriv χ 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ a b : FlatHolderData α 1,
          ‖a‖ + ‖b‖ ≤ ε ∧
          (∀ x : E, ‖x‖ ≤ r →
            oddReflection (fun z => a.1 z) (planeComplex x) =
              graphOddMixedCoefficient (deriv χ) x) ∧
          (∀ x : E, ‖x‖ ≤ r → x 1 ≠ 0 →
            evenZeroReflection (fun z => b.1 z) (planeComplex x) =
              graphOddNormalCoefficient (deriv χ) x) := by
  let κ : ContDiffBump (0 : ℂ) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hκ : ContDiff ℝ 1 (fun z : ℂ => κ z) := κ.contDiff
  have hcκ : HasCompactSupport (fun z : ℂ => κ z) :=
    κ.hasCompactSupport
  have hsκ :
      tsupport (fun z : ℂ => κ z) ⊆ closedBall (0 : ℂ) 1 := by
    change closure (Function.support (fun z : ℂ => κ z)) ⊆
      closedBall (0 : ℂ) 1
    refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    change κ z ≠ 0 at hz
    by_contra hn
    rw [mem_closedBall, dist_zero_right] at hn
    have hdist : κ.rOut ≤ dist z (0 : ℂ) := by
      change (1 : ℝ) ≤ dist z (0 : ℂ)
      rw [dist_zero_right]
      exact le_of_lt (lt_of_not_ge hn)
    exact hz (κ.zero_of_le_dist hdist)
  obtain ⟨t₀, ht₀, ht₀1, hsmall⟩ :=
    physical_graph_principal_coefficients_small
      hα1 hκ hcκ hsκ hχ hχ0 hε
  refine ⟨t₀ / 2, by positivity, by linarith, ?_⟩
  intro r hr hrr₀
  have ht : 0 < 2 * r := by positivity
  have htt₀ : 2 * r ≤ t₀ := by linarith
  obtain ⟨a, b, ha, hb, hab⟩ := hsmall (2 * r) ht htt₀
  have hscale : (2 * r)⁻¹ * r = (1 / 2 : ℝ) := by
    field_simp [ne_of_gt hr]
  have hcut :
      ∀ z : ℂ, ‖z‖ ≤ r → κ (((2 * r)⁻¹ : ℝ) • z) = 1 := by
    intro z hz
    apply κ.one_of_mem_closedBall
    change dist (((2 * r)⁻¹ : ℝ) • z) (0 : ℂ) ≤ (1 / 2 : ℝ)
    rw [dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    calc
      (2 * r)⁻¹ * ‖z‖ ≤ (2 * r)⁻¹ * r :=
        mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ht.le)
      _ = 1 / 2 := hscale
  have haBall :
      ∀ z : ℂ, ‖z‖ ≤ r →
        a.1 z = (-2 : ℝ) * deriv χ z.re := by
    intro z hz
    rw [ha z, hcut z hz, mul_one]
  have hbBall :
      ∀ z : ℂ, ‖z‖ ≤ r →
        b.1 z = (deriv χ z.re) ^ 2 := by
    intro z hz
    rw [hb z, hcut z hz, one_mul]
  refine ⟨a, b, hab, ?_, ?_⟩
  · intro x hx
    have hz : ‖planeComplex x‖ ≤ r := by
      rw [supportedPrincipal_planeComplex_norm]
      exact hx
    have hzc : ‖Complex.conjLIE (planeComplex x)‖ ≤ r := by
      change ‖(star (planeComplex x) : ℂ)‖ ≤ r
      simpa only [norm_star] using hz
    have hre := supportedPrincipal_planeComplex_re x
    have him := supportedPrincipal_planeComplex_im x
    have hcre : (Complex.conjLIE (planeComplex x)).re = x 0 := by
      change (planeComplex x).re = x 0
      exact hre
    have haz : a.1 (planeComplex x) = (-2 : ℝ) * deriv χ (x 0) := by
      rw [haBall (planeComplex x) hz, hre]
    have hac :
        a.1 (Complex.conjLIE (planeComplex x)) =
          (-2 : ℝ) * deriv χ (x 0) := by
      rw [haBall (Complex.conjLIE (planeComplex x)) hzc, hcre]
    have has :
        a.1 ((starRingEnd ℂ) (planeComplex x)) =
          (-2 : ℝ) * deriv χ (x 0) := hac
    rcases lt_trichotomy 0 (x 1) with hp | hzero | hn
    · simp [oddReflection, him, hp, not_lt_of_ge hp.le,
        haz, graphOddMixedCoefficient, Real.sign_of_pos hp]
    · have haxis : x 1 = 0 := hzero.symm
      simp [oddReflection, him, haxis, graphOddMixedCoefficient]
    · simp [oddReflection, him, hn, not_lt_of_ge hn.le,
        has, graphOddMixedCoefficient, Real.sign_of_neg hn]
  · intro x hx haxis
    have hz : ‖planeComplex x‖ ≤ r := by
      rw [supportedPrincipal_planeComplex_norm]
      exact hx
    have hzc : ‖Complex.conjLIE (planeComplex x)‖ ≤ r := by
      change ‖(star (planeComplex x) : ℂ)‖ ≤ r
      simpa only [norm_star] using hz
    have hre := supportedPrincipal_planeComplex_re x
    have him := supportedPrincipal_planeComplex_im x
    have hcre : (Complex.conjLIE (planeComplex x)).re = x 0 := by
      change (planeComplex x).re = x 0
      exact hre
    have hbz : b.1 (planeComplex x) = (deriv χ (x 0)) ^ 2 := by
      rw [hbBall (planeComplex x) hz, hre]
    have hbc :
        b.1 (Complex.conjLIE (planeComplex x)) =
          (deriv χ (x 0)) ^ 2 := by
      rw [hbBall (Complex.conjLIE (planeComplex x)) hzc, hcre]
    have hbs :
        b.1 ((starRingEnd ℂ) (planeComplex x)) =
          (deriv χ (x 0)) ^ 2 := hbc
    rcases lt_trichotomy 0 (x 1) with hp | hzero | hn
    · simp [evenZeroReflection, him, hp,
        hbz, graphOddNormalCoefficient]
    · exact False.elim (haxis hzero.symm)
    · simp [evenZeroReflection, him, hn, not_lt_of_ge hn.le,
        hbs, graphOddNormalCoefficient]

end RadialPower.SharpSchauder
