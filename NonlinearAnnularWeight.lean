import LinearCoreLogWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Metric
open scoped BigOperators
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem scaledBubbleWeight_distance_sq_le_one {σ δ:ℝ}
    (hσ:0 ≤ σ) (hδ:0 < δ) (ξ x:E) :
    ‖x-ξ‖^2*scaledBubbleWeight σ δ ξ x ≤ 1 := by
  have hr:0 ≤ ‖x-ξ‖:=norm_nonneg _
  have hb:1 ≤ 1+‖x-ξ‖/δ:=le_add_of_nonneg_right (div_nonneg hr hδ.le)
  have he:(1+‖x-ξ‖/δ)^2 ≤ (1+‖x-ξ‖/δ)^(2+σ):=by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hb (show (2:ℝ) ≤ 2+σ by linarith)
  have hs:δ^2*(1+‖x-ξ‖/δ)^2=(δ+‖x-ξ‖)^2:=by field_simp
  have hbound:‖x-ξ‖^2 ≤ δ^2*(1+‖x-ξ‖/δ)^(2+σ):=by
    have hh:=mul_le_mul_of_nonneg_left he (sq_nonneg δ)
    rw [hs] at hh
    nlinarith
  have hden:0 < δ^2*(1+‖x-ξ‖/δ)^(2+σ):=by positivity
  change ‖x-ξ‖^2*(1/(δ^2*(1+‖x-ξ‖/δ)^(2+σ))) ≤ 1
  rw [mul_one_div]
  exact (div_le_one hden).mpr hbound

/-- The actual full multi-bubble weight has the uniform r-squared bound
needed for annular rescaling; contributions from every other core are
controlled by their genuine separation and bounded matching shifts. -/
theorem actual_core_distance_sq_weight_bound {N:ℕ} {ρ H σ:ℝ}
    (hρ:0 < ρ) (_hH:0 ≤ H) (hσ:0 ≤ σ) :
    ∃C:ℝ,0 < C ∧ ∀p κ:ℝ,1 ≤ p → 0 < κ →
      ∀ell:Fin N→ℝ,(∀j,|ell j| ≤ H) → ∀ξ:Fin N→E,
      (∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) →
      ∀i,∀x∈ball (ξ i) (3*ρ),
        ‖x-ξ i‖^2*residualWeight σ (fun j=>Real.exp (-(p*concentrationRate κ+ell j))) ξ x ≤ C := by
  classical
  let Co:=ρ^(-(2+σ))*Real.exp (H*σ)
  let K:ℝ:=1+N*Co
  have hCo:0 ≤ Co:=by dsimp [Co]; positivity
  have hK:0 ≤ K:=by dsimp [K]; positivity
  refine ⟨1+(3*ρ)^2*K,by positivity,?_⟩
  intro p κ hp hκ ell hell ξ hsep i x hx
  let δ:=fun j=>Real.exp (-(p*concentrationRate κ+ell j))
  have hd (j:Fin N):0 < δ j:=Real.exp_pos _
  have hsum:∑j,scaledBubbleWeight σ (δ j) (ξ j) x ≤
      scaledBubbleWeight σ (δ i) (ξ i) x+N*Co := by
    calc
      _ ≤ ∑j,((if j=i then scaledBubbleWeight σ (δ i) (ξ i) x else 0)+Co) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj:j=i
        · simp only [hj,ite_true]; linarith
        · rw [if_neg hj,zero_add]
          exact actual_other_weight_bound (by linarith) hκ (hell j) hρ hσ (ξ j) x
            (other_core_distance hρ (hsep i j (Ne.symm hj)) hx)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hw:residualWeight σ δ ξ x ≤ scaledBubbleWeight σ (δ i) (ξ i) x+K:=by
    dsimp only [residualWeight,K]
    linarith
  have hown:=scaledBubbleWeight_distance_sq_le_one hσ (hd i) (ξ i) x
  have hr:‖x-ξ i‖ < 3*ρ:=by simpa only [mem_ball,dist_eq_norm] using hx
  have hrs:‖x-ξ i‖^2 ≤ (3*ρ)^2:=by nlinarith [norm_nonneg (x-ξ i)]
  have hh:=mul_le_mul_of_nonneg_left hw (sq_nonneg ‖x-ξ i‖)
  have hk:=mul_le_mul_of_nonneg_right hrs hK
  dsimp only [δ] at hh hown
  nlinarith

end RadialPower.NonlinearFixedPoint
