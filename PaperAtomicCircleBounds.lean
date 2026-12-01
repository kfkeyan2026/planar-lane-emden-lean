import PaperGreenPairInterior
import ReducedTestingWeightDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ReducedEquations
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- A fixed positive isolated radius is selected from the actual finite
interior centers, before any eventual sequence bounds. -/
theorem finite_interior_isolating_radius {Ω : Set E} (hΩ : IsOpen Ω)
    (F : Finset E) {a : E} (ha : a ∈ Ω) :
    ∃ r > 0, closedBall a r ⊆ Ω ∧ ∀ z ∈ F, z ≠ a → r < dist z a := by
  classical
  let U : Set E := Ω \ (F.erase a : Set E)
  have hU : IsOpen U := hΩ.sdiff (F.erase a).finite_toSet.isClosed
  have haU : a ∈ U := ⟨ha,by simp⟩
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds haU)
  have hsub : closedBall a (d/2) ⊆ U := fun x hx =>
    hball (lt_of_le_of_lt hx (half_lt_self hd))
  refine ⟨d/2,half_pos hd,fun x hx => (hsub hx).1,?_⟩
  intro z hz hza
  by_contra! hn
  exact (hsub hn).2 (Finset.mem_erase.mpr ⟨hza,hz⟩)

/-- C0 and actual derivative convergence on a compact imply a common
eventual bound for the actual scaled values and coordinate derivatives. -/
theorem compact_scaled_C1_eventually_bounded
    {S : Set E} (hSc : IsCompact S) (f : ℕ → E → ℝ) (s : ℕ → ℝ) (g : E → ℝ)
    (hf : ∀ n x, x ∈ S → DifferentiableAt ℝ (f n) x)
    (hg : ∀ x ∈ S, ContDiffAt ℝ 1 g x)
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, |s n*f n x-g x| < ε)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖fderiv ℝ (fun y => s n*f n y-g y) x‖ < ε) :
    ∃ M > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |s n*f n x| ≤ M ∧ ∀ j : Fin 2, |s n*coordinatePartial (f n) j x| ≤ M := by
  obtain ⟨A,hA⟩ := hSc.exists_bound_of_continuousOn
    (show ContinuousOn g S from fun x hx => (hg x hx).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hSc.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ g) S from
      fun x hx => ((hg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  let M := |A|+|B|+2
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  filter_upwards [hv 1 (by norm_num),hd 1 (by norm_num)] with n hn hd x hx
  have hval : |s n*f n x| ≤ M := by
    have ht : |s n*f n x| ≤ |s n*f n x-g x|+|g x| := by
      simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add (s n*f n x) (g x)
    have hb : |g x| ≤ A := hA x hx
    have hsmall := hn x hx
    dsimp [M]
    linarith [le_abs_self A,abs_nonneg B]
  have hder : ‖fderiv ℝ (fun y => s n*f n y) x‖ ≤ M := by
    have he : fderiv ℝ (fun y => s n*f n y-g y) x =
        fderiv ℝ (fun y => s n*f n y) x-fderiv ℝ g x := by
      change fderiv ℝ ((fun y => s n*f n y)-g) x= _
      exact fderiv_sub ((hf n x hx).const_mul (s n)) ((hg x hx).differentiableAt one_ne_zero)
    have hs := hd x hx
    rw [he] at hs
    have hb := hB x hx
    have ht := norm_le_norm_sub_add (fderiv ℝ (fun y => s n*f n y) x) (fderiv ℝ g x)
    dsimp [M]
    linarith [le_abs_self B,abs_nonneg A]
  refine ⟨hval,fun j => ?_⟩
  have hh := (coordinatePartial_le_fderiv_norm (fun y => s n*f n y) x j).trans hder
  simpa only [coordinatePartial,fderiv_const_mul (hf n x hx),smul_apply,
    smul_eq_mul] using hh

end PlanarArxiv.Concentration
