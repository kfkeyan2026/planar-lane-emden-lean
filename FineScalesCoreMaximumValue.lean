import FineScalesWholeCoreMax

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric
namespace RadialPower.FineScales

theorem isGreatest_open_core_value {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} {c x : E} {r : ℝ} (hx : x ∈ ball c r)
    (hmax : IsMaxOn f (closedBall c r) x) :
    IsGreatest (f '' ball c r) (f x) := by
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro v ⟨y, hy, rfl⟩
  exact hmax (ball_subset_closedBall hy)

theorem open_core_sSup_eq_peak {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} {c x : E} {r : ℝ} (hx : x ∈ ball c r)
    (hmax : IsMaxOn f (closedBall c r) x) :
    sSup (f '' ball c r) = f x :=
  (isGreatest_open_core_value hx hmax).csSup_eq

end RadialPower.FineScales
