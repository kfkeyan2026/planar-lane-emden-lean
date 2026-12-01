import NonlinearExponentialSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.NonlinearFixedPoint
open ProjectionCell

/-- The genuine multiplier estimate absorbs the quadratic source and the
correction term. The required multiplier smallness is a conclusion. -/
theorem nonlinear_multiplier_absorption {p a CR CN M Cc F Z B:ℝ}
    (hp:1 ≤ p) (ha:0 ≤ a) (hCN:0 ≤ CN) (hM:0 ≤ M) (hCc:0 ≤ Cc)
    (hsmall:p^2*a ≤ 1)
    (hF:F ≤ CR*a/p+4*CN*p*M^2*a^2) (hZ:Z ≤ 2*M*a)
    (hB:B ≤ Cc*(F+a*Z)) :
    B ≤ Cc*(CR+4*CN*M^2+2*M)*a/p := by
  have hp0:0 < p:=zero_lt_one.trans_le hp
  have hpa:p*a ≤ 1 := by
    have hh:=mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hp0.le ha)
    nlinarith [hsmall]
  have hquad:p*a^2 ≤ a/p := by
    apply (le_div_iff₀ hp0).mpr
    have hh:=mul_le_mul_of_nonneg_right hsmall ha
    nlinarith [hh]
  have hsq:a^2 ≤ a/p := by
    apply (le_div_iff₀ hp0).mpr
    have hh:=mul_le_mul_of_nonneg_right hpa ha
    nlinarith [hh]
  have hF':F ≤ (CR+4*CN*M^2)*(a/p) := by
    calc
      F ≤ CR*a/p+4*CN*p*M^2*a^2 := hF
      _ = CR*(a/p)+(4*CN*M^2)*(p*a^2) := by ring
      _ ≤ CR*(a/p)+(4*CN*M^2)*(a/p) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hquad (show 0 ≤ 4*CN*M^2 by positivity))
      _ = _ := by ring
  have hZ':a*Z ≤ (2*M)*(a/p) := by
    calc
      a*Z ≤ a*(2*M*a) := mul_le_mul_of_nonneg_left hZ ha
      _ = (2*M)*a^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  calc
    B ≤ Cc*(F+a*Z) := hB
    _ ≤ Cc*((CR+4*CN*M^2)*(a/p)+(2*M)*(a/p)) :=
      mul_le_mul_of_nonneg_left (add_le_add hF' hZ') hCc
    _ = _ := by ring

/-- The literal concentration rate supplies one threshold and one positive
constant before all parameters and actual forcing/correction/multiplier sizes. -/
theorem uniform_nonlinear_multiplier_smallness {k₀ k₁ η CR CN M Cc:ℝ}
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hη:0 < η)
    (hCR:0 ≤ CR) (hCN:0 ≤ CN) (hM:0 ≤ M) (hCc:0 ≤ Cc) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p κ:ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      let a:=(Real.exp (-(p*concentrationRate κ)))^η
      ∀F Z B:ℝ,F ≤ CR*a/p+4*CN*p*M^2*a^2 → Z ≤ 2*M*a →
      B ≤ Cc*(F+a*Z) → B ≤ C*a/p := by
  obtain ⟨P,hP,hh⟩:=actual_concentration_contraction_threshold
    (M:=1) (D:=1) (C₀:=1) hk₀ hk hη zero_lt_one zero_le_one zero_lt_one
  let C:ℝ:=Cc*(CR+4*CN*M^2+2*M)+1
  have hC:0 < C:=by dsimp [C]; positivity
  refine ⟨max 1 P,C,zero_lt_one.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hp hκ a F Z B hF hZ hB
  have hp1:1 ≤ p:=(le_max_left _ _).trans hp
  have hp0:0 < p:=zero_lt_one.trans_le hp1
  obtain ⟨ha,_,hsmall⟩:=hh p κ ((le_max_right _ _).trans hp) hκ
  have hs:p^2*a ≤ 1 := by dsimp [a]; nlinarith [hsmall]
  have hb:=nonlinear_multiplier_absorption hp1 ha.le hCN hM hCc hs hF hZ hB
  apply hb.trans
  apply (div_le_div_iff_of_pos_right hp0).mpr
  exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) ha.le

end RadialPower.NonlinearFixedPoint
