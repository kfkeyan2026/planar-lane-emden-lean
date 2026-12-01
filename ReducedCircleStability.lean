import ReducedPoleFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem circleStressFlux_difference_le {ξ : E} {R M δ : ℝ}
    (hR : 0≤R) (hM : 0≤M) (hδ : 0≤δ) {A B A₀ B₀ : E→E}
    (hA : Continuous (fun θ=>A (ξ+R • circleNormal θ)))
    (hB : Continuous (fun θ=>B (ξ+R • circleNormal θ)))
    (hA₀ : Continuous (fun θ=>A₀ (ξ+R • circleNormal θ)))
    (hB₀ : Continuous (fun θ=>B₀ (ξ+R • circleNormal θ)))
    (hAd : ∀θ,‖A (ξ+R • circleNormal θ)-A₀ (ξ+R • circleNormal θ)‖≤δ)
    (hBd : ∀θ,‖B (ξ+R • circleNormal θ)-B₀ (ξ+R • circleNormal θ)‖≤δ)
    (hBM : ∀θ,‖B (ξ+R • circleNormal θ)‖≤M)
    (hA₀M : ∀θ,‖A₀ (ξ+R • circleNormal θ)‖≤M) :
    ‖circleStressFlux ξ R A B-circleStressFlux ξ R A₀ B₀‖≤12*Real.pi*R*M*δ := by
  have hp (θ : ℝ) :
      ‖crossStress (A (ξ+R • circleNormal θ)) (B (ξ+R • circleNormal θ)) (circleNormal θ)-
        crossStress (A₀ (ξ+R • circleNormal θ)) (B₀ (ξ+R • circleNormal θ)) (circleNormal θ)‖≤6*M*δ := by
    have hb := crossStress_difference_norm_le (A (ξ+R • circleNormal θ))
      (B (ξ+R • circleNormal θ)) (A₀ (ξ+R • circleNormal θ))
      (B₀ (ξ+R • circleNormal θ)) (circleNormal θ)
    rw [circleNormal_norm,mul_one] at hb
    have h1 := mul_le_mul (hAd θ) (hBM θ) (norm_nonneg _) hδ
    have h2 := mul_le_mul (hA₀M θ) (hBd θ) (norm_nonneg _) hM
    nlinarith
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= -Real.pi) (b:=Real.pi) (fun θ _=>hp θ)
  have hlen : |Real.pi- -Real.pi|=2*Real.pi := by
    rw [abs_of_pos (by linarith [Real.pi_pos] : 0<Real.pi- -Real.pi)]
    ring
  rw [hlen] at hi
  unfold circleStressFlux
  rw [← smul_sub,← intervalIntegral.integral_sub
    ((crossStress_continuous hA hB circleNormal_continuous).intervalIntegrable _ _)
    ((crossStress_continuous hA₀ hB₀ circleNormal_continuous).intervalIntegrable _ _),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_left hi hR).trans_eq (by ring)

def circleEnergyFlux (ξ : E) (R : ℝ) (F : E→ℝ) : E :=
  R • ∫ θ in -Real.pi..Real.pi,F (ξ+R • circleNormal θ) • circleNormal θ

theorem circleEnergyFlux_norm_le {ξ : E} {R ε : ℝ} (hR : 0≤R) {F : E→ℝ}
    (hF : ∀θ,|F (ξ+R • circleNormal θ)|≤ε) :
    ‖circleEnergyFlux ξ R F‖≤2*Real.pi*R*ε := by
  have hp (θ : ℝ) : ‖F (ξ+R • circleNormal θ) • circleNormal θ‖≤ε := by
    rw [norm_smul,Real.norm_eq_abs,circleNormal_norm,mul_one]
    exact hF θ
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= -Real.pi) (b:=Real.pi) (fun θ _=>hp θ)
  have hlen : |Real.pi- -Real.pi|=2*Real.pi := by
    rw [abs_of_pos (by linarith [Real.pi_pos] : 0<Real.pi- -Real.pi)]
    ring
  rw [hlen] at hi
  unfold circleEnergyFlux
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_left hi hR).trans_eq (by ring)

theorem crossStress_smul_smul (a b : ℝ) (A B n : E) :
    crossStress (a • A) (b • B) n=(a*b) • crossStress A B n := by
  simp only [crossStress,real_inner_smul_left,real_inner_smul_right,smul_smul,smul_add,smul_sub]
  module

theorem circleStressFlux_smul (ξ : E) (R a b : ℝ) (A B : E→E) :
    circleStressFlux ξ R (fun x=>a • A x) (fun x=>b • B x)=
      (a*b) • circleStressFlux ξ R A B := by
  unfold circleStressFlux
  simp_rw [crossStress_smul_smul]
  rw [intervalIntegral.integral_smul,smul_smul,smul_smul,mul_comm R]

end RadialPower.ReducedEquations
