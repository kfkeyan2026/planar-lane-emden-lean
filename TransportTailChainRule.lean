import TransportPhysicalCalculus

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set
open scoped Topology

namespace RadialPower.Transport

/-- A moving value tail contains both the radius derivative and the genuine
fixed-radius parameter derivative. This algebraic bridge is applied to the
actual finite profile and its actual mass and logarithmic moment. -/
theorem moving_value_tail_hasDerivAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : ℝ → ℝ → V) (a c : ℝ → V) (σ r : ℝ → ℝ)
    (σ' r' : ℝ) (wr ws : V)
    (hσ : HasDerivAt σ σ' 0) (hr : HasDerivAt r r' 0)
    (hr0 : 0 < r 0)
    (hw : HasDerivAt (fun t => w (σ t) (r t)) (r' • wr + σ' • ws) 0)
    (hfixed : HasDerivAt (fun s => w s (r 0)) ws (σ 0))
    (ha : DifferentiableAt ℝ a (σ 0))
    (hc : DifferentiableAt ℝ c (σ 0)) :
    HasDerivAt
      (fun t => w (σ t) (r t) + Real.log (r t) • a (σ t) - c (σ t))
      (r' • (wr + (r 0)⁻¹ • a (σ 0)) +
        σ' • deriv (fun s => w s (r 0) + Real.log (r 0) • a s - c s) (σ 0)) 0 := by
  have hs := (hfixed.add (ha.hasDerivAt.const_smul (Real.log (r 0)))).sub hc.hasDerivAt
  have hh := (hw.add ((hr.log hr0.ne').smul (ha.hasDerivAt.scomp 0 hσ))).sub
    (hc.hasDerivAt.scomp 0 hσ)
  convert hh using 1
  · rfl
  · rw [show deriv (fun s => w s (r 0) + Real.log (r 0) • a s - c s) (σ 0) =
        ws + Real.log (r 0) • deriv a (σ 0) - deriv c (σ 0) from hs.deriv]
    simp only [div_eq_mul_inv, smul_add, smul_sub, smul_smul, Function.comp_apply]
    module

end RadialPower.Transport
