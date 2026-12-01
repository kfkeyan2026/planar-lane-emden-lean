import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem cutoff_radius_hasDerivAt {L : ℝ → ℝ} {dL ρ B : ℝ}
    (hL : HasDerivAt L dL 0) (hρ : 0<ρ) (hB : 0≤B)
    (x q W v : E) (hW : ‖W‖≤B) (hv : ‖v‖≤1)
    (hnear : ‖x-q‖<ρ → W=v) :
    ∃ γ : ℝ, |γ|≤(B+1)/ρ ∧
      HasDerivAt (fun t : ℝ => Real.exp (L t)*‖(x+t • W)-(q+t • v)‖)
        ((dL+γ)*(Real.exp (L 0)*‖x-q‖)) 0 := by
  by_cases hclose : ‖x - q‖ < ρ
  · have hEq : W = v := hnear hclose
    have hdisp (t : ℝ) : (x + t • W) - (q + t • v) = x - q := by
      rw [hEq]
      abel
    refine ⟨0, ?_, ?_⟩
    · simp only [abs_zero]
      exact div_nonneg (by linarith) (le_of_lt hρ)
    · have hconst := hL.exp.mul_const ‖x - q‖
      have hvalue :
          (dL + 0) * (Real.exp (L 0) * ‖x - q‖) =
            (Real.exp (L 0) * dL) * ‖x - q‖ := by
        ring
      rw [hvalue]
      simpa only [hdisp] using hconst
  · have hd : ρ ≤ ‖x - q‖ := le_of_not_gt hclose
    have hdpos : 0 < ‖x - q‖ := lt_of_lt_of_le hρ hd
    have hne : x - q ≠ 0 := norm_pos_iff.mp hdpos
    let N : E →L[ℝ] ℝ := fderiv ℝ (norm : E → ℝ) (x - q)
    let γ : ℝ := N (W - v) / ‖x - q‖
    have hF : DifferentiableAt ℝ (norm : E → ℝ) (x - q) :=
      (contDiffAt_norm ℝ hne : ContDiffAt ℝ 1 (norm : E → ℝ) (x - q)).differentiableAt
        (by simp)
    have hcurve :
        HasDerivAt (fun t : ℝ => (x + t • W) - (q + t • v)) (W - v) 0 := by
      have hx : HasDerivAt (fun t : ℝ => x + t • W) W 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add x
      have hq : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      exact hx.sub hq
    have hnorm :
        HasDerivAt (fun t : ℝ => ‖(x + t • W) - (q + t • v)‖)
          (N (W - v)) 0 := by
      exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp)
    have hN : ‖N‖ ≤ 1 := by
      simpa only [N, NNReal.coe_one] using
        norm_fderiv_le_of_lipschitz ℝ
          (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ)) (x₀ := x - q)
    have hnum : |N (W - v)| ≤ B + 1 := by
      calc
        |N (W - v)| = ‖N (W - v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖N‖ * ‖W - v‖ := N.le_opNorm _
        _ ≤ 1 * ‖W - v‖ :=
          mul_le_mul_of_nonneg_right hN (norm_nonneg _)
        _ ≤ B + 1 := by
          have hsub := norm_sub_le W v
          linarith
    have hcancel : γ * ‖x - q‖ = N (W - v) := by
      exact div_mul_cancel₀ _ (ne_of_gt hdpos)
    refine ⟨γ, ?_, ?_⟩
    · change |N (W - v) / ‖x - q‖| ≤ (B + 1) / ρ
      rw [abs_div, abs_of_pos hdpos]
      apply (div_le_iff₀ hdpos).2
      have hquot : 0 ≤ (B + 1) / ρ :=
        div_nonneg (by linarith) (le_of_lt hρ)
      have hquot_mul : (B + 1) / ρ * ρ = B + 1 :=
        div_mul_cancel₀ _ (ne_of_gt hρ)
      nlinarith
    · have hvalue :
          (dL + γ) * (Real.exp (L 0) * ‖x - q‖) =
            (Real.exp (L 0) * dL) * ‖x - q‖ +
              Real.exp (L 0) * N (W - v) := by
        calc
          (dL + γ) * (Real.exp (L 0) * ‖x - q‖) =
              Real.exp (L 0) * (dL * ‖x - q‖ + γ * ‖x - q‖) := by
                ring
          _ = (Real.exp (L 0) * dL) * ‖x - q‖ +
                Real.exp (L 0) * N (W - v) := by
              rw [hcancel]
              ring
      rw [hvalue]
      have hh := hL.exp.mul hnorm
      change HasDerivAt
        (fun t : ℝ => Real.exp (L t) * ‖(x + t • W) - (q + t • v)‖)
        ((Real.exp (L 0) * dL) * ‖(x + (0 : ℝ) • W) - (q + (0 : ℝ) • v)‖ +
          Real.exp (L 0) * N (W - v)) 0 at hh
      simpa only [zero_smul, add_zero] using hh

end RadialPower.Matching
