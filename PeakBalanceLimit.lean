import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite dimensional limit argument in Theorem 5.3 (lines 3990-4000).
This proves the selection step given convergence of the normalized logarithmic
balance defect. It does not prove that PDE solutions satisfy that hypothesis.
-/

namespace PlanarPeakBalance
open Filter
open scoped Topology

theorem parameter_selected_by_balance
    (θ x y : ℕ → ℝ) (A B : ℝ)
    (hx : Tendsto x atTop (𝓝 A))
    (hy : Tendsto y atTop (𝓝 B))
    (hAB : A + B ≠ 0)
    (hdefect : Tendsto (fun n => θ n * x n - (1 - θ n) * y n) atTop (𝓝 0)) :
    Tendsto θ atTop (𝓝 (B / (A + B))) := by
  have hsum : Tendsto (fun n => x n + y n) atTop (𝓝 (A + B)) := hx.add hy
  have hnz : ∀ᶠ n in atTop, x n + y n ≠ 0 := hsum.eventually (eventually_ne_nhds hAB)
  have hquot := (hdefect.add hy).div hsum hAB
  simp only [zero_add] at hquot
  apply hquot.congr'
  filter_upwards [hnz] with n hn
  apply (div_eq_iff hn).2
  ring

end PlanarPeakBalance

#print axioms PlanarPeakBalance.parameter_selected_by_balance
