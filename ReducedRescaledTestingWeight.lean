import ReducedTestingWeightDerivative
import ReducedForceMultiplier
import ReducedActualCorrectionIBP

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear LinearInverse ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rescaled_translation_weight_eq_kernel {χ : ℝ → ℝ} {ρ δ R : ℝ}
    (_hρ : 0 < ρ) (hδ : 0 < δ) (_hR : 0 < R) (hscale : δ*R ≤ ρ)
    (hone : ∀ s,0 ≤ s → s ≤ ρ → χ s=1) (ξ y : E) (l : Fin 2)
    (hy : y∈ball (0:E) R) :
    δ^2*translationTestingWeight χ δ ξ l (ξ+δ • y)=normalizedTranslationKernel l y := by
  have hn : ‖y‖ < R := by simpa only [mem_ball,dist_zero_right] using hy
  have hc : χ ‖ξ+δ • y-ξ‖=1 := by
    apply hone _ (norm_nonneg _)
    simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left hn.le hδ.le).trans hscale
  rw [translationTestingWeight_eq_kernel,hc,one_mul]
  simp only [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  field_simp [hδ.ne']

theorem rescaled_projected_source_eq_kernel {N : ℕ} {χ : ℝ → ℝ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R)
    (hone : ∀ s,0 ≤ s → s ≤ ρ → χ s=1)
    (hcut : ∀ s,2*ρ ≤ s → χ s=0) {ξ : Fin N → E}
    (hsep : ∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (δ : Fin N → ℝ) (hδ : ∀ i,0 < δ i) (hscale : ∀ i,δ i*R ≤ ρ)
    (c : Fin N×Fin 2 → ℝ) (i : Fin N) {y : E} (hy : y∈ball (0:E) R) :
    (δ i)^2*(∑j:Fin N×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2
      (ξ i+δ i • y))=∑l:Fin 2,c (i,l)*normalizedTranslationKernel l y := by
  have hy' : ‖y‖ < R := by simpa only [mem_ball,dist_zero_right] using hy
  have hx : ξ i+δ i • y∈closedBall (ξ i) (3*ρ) := by
    simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos (hδ i)]
    have hh := (mul_le_mul_of_nonneg_left hy'.le (hδ i).le).trans (hscale i)
    linarith
  rw [projected_source_eq_own_core hρ hcut hsep δ c i hx,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [←mul_assoc,mul_comm ((δ i)^2) (c (i,l)),mul_assoc,
    rescaled_translation_weight_eq_kernel hρ (hδ i) hR (hscale i) hone (ξ i) y l hy]

/-- The physical matching scale is uniformly small on any fixed inner ball.
The threshold precedes every actual background and every center. -/
theorem actual_matching_scale_inner_ball {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ)
    {R : ℝ} (hR : 0 < R) :
    ∃ P : ℝ,0 < P ∧ ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → ∀ i:Fin N,
      Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1))*R ≤ ρ := by
  let c₀ : ℝ := k₀/(2*(1+k₁))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; have : 0 < k₁ := hk₀.trans_le hk; positivity
  let P : ℝ := (|H|+|Real.log (ρ/R)|+1)/c₀+1
  refine ⟨P,by dsimp only [P]; positivity,?_⟩
  intro d hdp i
  have hpc : |H|+|Real.log (ρ/R)|+1 ≤ d.p*c₀ :=
    (div_le_iff₀ hc₀).mp (by dsimp only [P] at hdp; linarith)
  have hp0 : 0 ≤ d.p := by linarith [d.hp]
  have hpr := mul_le_mul_of_nonneg_left
    (ProjectionCell.concentrationRate_compact_bounds hk₀ d.hκ).2.1 hp0
  change d.p*c₀ ≤ d.p*ProjectionCell.concentrationRate d.κ at hpr
  have hz := (abs_le.mp (d.hz i).1).1
  have he : -(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1) ≤ Real.log (ρ/R) := by
    linarith [le_abs_self H,neg_abs_le (Real.log (ρ/R))]
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_log (div_pos hρ hR)] at hh
  exact (le_div_iff₀ hR).mp hh

end RadialPower.ReducedEquations
