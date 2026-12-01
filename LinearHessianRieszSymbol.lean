import LinearDirectionalFourierKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ × ℝ

/-- Two actual directional symbols composed with the negative Laplace
symbol give the Hessian symbol, including the zero frequency. -/
theorem directionalRieszSymbol_hessian (i j : Fin 2) (ξ : P) :
    directionalRieszSymbol i ξ * directionalRieszSymbol j ξ *
      (4 * (Real.pi : ℂ)^2 * (ξ.1^2 + ξ.2^2 : ℝ)) =
      -4 * (Real.pi : ℂ)^2 * (if i=0 then ξ.1 else ξ.2 : ℝ) *
        (if j=0 then ξ.1 else ξ.2 : ℝ) := by
  let z : ℂ := ⟨ξ.1,ξ.2⟩
  by_cases hz : z = 0
  · have h1 : ξ.1 = 0 := congrArg Complex.re hz
    have h2 : ξ.2 = 0 := congrArg Complex.im hz
    simp [directionalRieszSymbol,h1,h2]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hs : ‖z‖^2 = ξ.1^2+ξ.2^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp [z]
      ring
    have hnC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    unfold directionalRieszSymbol
    change (Complex.I * (((if i=0 then ξ.1 else ξ.2)/‖z‖ : ℝ):ℂ)) *
      (Complex.I * (((if j=0 then ξ.1 else ξ.2)/‖z‖ : ℝ):ℂ)) * _ = _
    rw [← hs]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring

end RadialPower.ProjectedLinear
