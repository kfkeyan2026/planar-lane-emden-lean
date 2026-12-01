import NonlinearProfilePlanarJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set RadialShooting
open scoped ContDiff
namespace RadialPower.NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem finitePower_compact_iterated_jets {p q s S R:ℝ} (a:PowerSolution p q s)
    (hp:1<p) (hq:1<q) (hs:s≤S) (hR:0≤R) {x:E} (hx:‖x‖≤R)
    {n:ℕ} (hn:1≤n) (hn2:n≤2) :
    ‖iteratedFDeriv ℝ n (fun y:E=>a.u ‖y‖) x‖+
      ‖iteratedFDeriv ℝ n (fun y:E=>a.v ‖y‖) x‖≤(1+Real.exp S)*(R+5) := by
  have hh := (finitePower_compact_planar_jets a hp hq hs hR).2.2 x hx
  have hnorm (f:E→ℝ) : ‖fderiv ℝ (fderiv ℝ f) x‖=‖iteratedFDeriv ℝ 2 f x‖ := by
    simpa only [norm_iteratedFDeriv_one] using
      (norm_iteratedFDeriv_fderiv (𝕜:=ℝ) (n:=1) (f:=f) (x:=x))
  rw [hnorm,hnorm] at hh
  interval_cases n
  · simp only [norm_iteratedFDeriv_one]
    linarith [norm_nonneg (iteratedFDeriv ℝ 2 (fun y:E=>a.u ‖y‖) x),
      norm_nonneg (iteratedFDeriv ℝ 2 (fun y:E=>a.v ‖y‖) x)]
  · linarith [norm_nonneg (fderiv ℝ (fun y:E=>a.u ‖y‖) x),
      norm_nonneg (fderiv ℝ (fun y:E=>a.v ‖y‖) x)]

end RadialPower.NonlinearFixedPoint
