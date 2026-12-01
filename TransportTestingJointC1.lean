import TransportTestingCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Matching
open ReducedEquations ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal testing weight is jointly C1 in logarithmic scale, pole,
and spatial point, including the pole itself. -/
theorem translation_testing_exp_joint_contDiff
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1) (j : Fin 2) :
    ContDiff ℝ 1 (fun q : (ℝ × Plane) × Plane =>
      translationTestingWeight χ (Real.exp (-q.1.1)) q.1.2 j q.2) := by
  have hcut : ContDiff ℝ 1 (fun y : Plane => χ ‖y‖) := by
    convert! radial_cutoff_contDiff (n := 1) hχ hnear (0 : Plane) using 1
    funext y
    simp only [sub_zero]
  have hker : ContDiff ℝ 1 (normalizedTranslationKernel j) :=
    (normalizedTranslationKernel_contDiff j).of_le (by simp)
  have hd : ContDiff ℝ 1 (fun q : (ℝ × Plane) × Plane => q.2 - q.1.2) :=
    contDiff_snd.sub (contDiff_snd.comp contDiff_fst)
  have he : ContDiff ℝ 1 (fun q : (ℝ × Plane) × Plane => Real.exp q.1.1) :=
    Real.contDiff_exp.comp (contDiff_fst.comp contDiff_fst)
  have h := ((hcut.comp hd).mul (he.pow 2)).mul (hker.comp (he.smul hd))
  convert! h using 1
  funext q
  rw [translationTestingWeight_eq_kernel, Real.exp_neg, inv_inv]
  rfl

end RadialPower.Matching
