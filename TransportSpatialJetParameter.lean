import TransportMovingAffineTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Transport

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem spatial_two_jet_taylor_hasDerivAt
    (F : ℝ → E → ℝ) (D : E → ℝ) (x : E)
    (hF : ∀ t, ContDiffAt ℝ 2 (F t) x) (hD : ContDiffAt ℝ 2 D x)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ, n≤1 →
      ‖iteratedFDeriv ℝ n (F t-F 0-t • D) x‖≤ε*|t|) :
    HasDerivAt (fun t => F t x) (D x) 0 ∧
    HasDerivAt (fun t => fderiv ℝ (F t) x) (fderiv ℝ D x) 0 := by
  have hres (t : ℝ) :
      fderiv ℝ (F t - F 0 - t • D) x =
        fderiv ℝ (F t) x - fderiv ℝ (F 0) x -
          t • fderiv ℝ D x := by
    have hdt := ((hF t).differentiableAt (by norm_num)).hasFDerivAt
    have hd0 := ((hF 0).differentiableAt (by norm_num)).hasFDerivAt
    have hdD := (hD.differentiableAt (by norm_num)).hasFDerivAt
    exact ((hdt.sub hd0).sub (hdD.const_smul t)).fderiv
  constructor
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hTaylor ε hε] with t ht
    have hb := ht 0 (by norm_num)
    simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_zero, Real.norm_eq_abs] using hb
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hTaylor ε hε] with t ht
    have hb := ht 1 (by norm_num)
    rw [norm_iteratedFDeriv_one, hres t] at hb
    simpa only [sub_zero, Real.norm_eq_abs] using hb

end RadialPower.Transport
