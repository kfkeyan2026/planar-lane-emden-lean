import LinearTestingWeightBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Radial cutoff smoothness at its centre follows from the actual constant
germ; smoothness of the norm is used only away from the centre. -/
theorem radial_cutoff_contDiff {χ : ℝ → ℝ} {n : ℕ∞}
    (hχ : ContDiff ℝ n χ) (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1) (ξ : E) :
    ContDiff ℝ n (fun x : E => χ ‖x-ξ‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=ξ
  · subst x
    apply (contDiffAt_const : ContDiffAt ℝ n (fun _ : E => (1:ℝ)) ξ).congr_of_eventuallyEq
    have hn : ContinuousAt (fun y : E => ‖y-ξ‖) ξ := by fun_prop
    have ht : Tendsto (fun y : E => ‖y-ξ‖) (𝓝 ξ) (𝓝 (0:ℝ)) := by
      simpa only [sub_self,norm_zero] using hn.tendsto
    exact ht.eventually hnear
  · exact hχ.contDiffAt.comp x
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx))

/-- Literal manuscript translation weights are genuinely smooth, including
the centre. The radial Liouville factor becomes a nonsingular rational function. -/
theorem translationTestingWeight_contDiff {χ : ℝ → ℝ} {n : ℕ∞}
    (hχ : ContDiff ℝ n χ) (hnear : ∀ᶠ r in 𝓝 (0:ℝ),χ r=1)
    (δ : ℝ) (ξ : E) (j : Fin 2) :
    ContDiff ℝ n (translationTestingWeight χ δ ξ j) := by
  let y : E → E := fun x => δ⁻¹ • (x-ξ)
  have hy : ContDiff ℝ n y := by dsimp [y]; fun_prop
  have hn : ContDiff ℝ n (fun x => ‖y x‖^2) := (contDiff_norm_sq ℝ).comp hy
  have hden : ContDiff ℝ n (fun x => 8+‖y x‖^2) := contDiff_const.add hn
  have hden0 (x : E) : (8:ℝ)+‖y x‖^2≠0 := by positivity
  have hc : ContDiff ℝ n (fun x => y x j) := by fun_prop
  have hr : ContDiff ℝ n (fun x => 64/(8+‖y x‖^2)^2) :=
    contDiff_const.div (hden.pow 2) (fun x => pow_ne_zero 2 (hden0 x))
  have hh := (((radial_cutoff_contDiff hχ hnear ξ).mul
    (contDiff_const (c := δ⁻¹^2))).mul hr).mul
    (hc.div hden hden0)
  convert! hh using 1
  ext x
  simp only [translationTestingWeight,y,equalProfile_exp,Pi.div_apply]

end RadialPower.ProjectedLinear


