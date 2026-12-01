import SharpActualPotentialDifference
import NonlinearWeightedSize

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric
open scoped BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual multiplication by two closed continuous coefficients, with the
component order required by the coupled operator. -/
def coupledPotentialMultiplier {Ω:Set E} (A B:closure Ω →ᵇ ℝ) :
    ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :=
  ((ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) A).comp
    (ContinuousLinearMap.snd ℝ _ _)).prod
  ((ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) B).comp
    (ContinuousLinearMap.fst ℝ _ _))

theorem coupledPotentialMultiplier_apply {Ω:Set E} (A B:closure Ω →ᵇ ℝ)
    (f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    coupledPotentialMultiplier A B f=(A*f.2,B*f.1) := rfl

theorem coupledPotentialMultiplier_weighted {Ω:Set E} {w:E→ℝ}
    (A B:closure Ω →ᵇ ℝ) {D:ℝ} (hD:0 ≤ D)
    (hw:∀x∈Ω,0 < w x)
    (hAB:∀x (hx:x∈Ω),|A ⟨x,subset_closure hx⟩|+|B ⟨x,subset_closure hx⟩| ≤ D*w x)
    (f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    pairWeightedSize w (coupledPotentialMultiplier A B f) ≤ 2*D*‖f‖ := by
  have hp:∀x∈Ω,
      (|closedDatumExtension (A*f.2) x|+|closedDatumExtension (B*f.1) x|)/w x ≤ D*‖f‖:=by
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx),
      closedDatumExtension_apply _ x (subset_closure hx)]
    simp only [BoundedContinuousFunction.mul_apply,abs_mul]
    apply (div_le_iff₀ (hw x hx)).mpr
    have h1:|f.1 ⟨x,subset_closure hx⟩| ≤ ‖f‖:=
      (f.1.norm_coe_le_norm _).trans (norm_fst_le f)
    have h2:|f.2 ⟨x,subset_closure hx⟩| ≤ ‖f‖:=
      (f.2.norm_coe_le_norm _).trans (norm_snd_le f)
    have hmul:=mul_le_mul_of_nonneg_right (hAB x hx) (norm_nonneg f)
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (A ⟨x,subset_closure hx⟩)),
      mul_le_mul_of_nonneg_left h1 (abs_nonneg (B ⟨x,subset_closure hx⟩))]
  have hh:=(paired_starGauge_bound (mul_nonneg hD (norm_nonneg f)) hw hp).2.2
  simpa only [pairWeightedSize,coupledPotentialMultiplier_apply,closedWeightedSize,mul_assoc] using hh

theorem pairWeightedSize_add {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} (hw:∀x∈Ω,1 ≤ w x)
    (f g:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    pairWeightedSize w (f+g) ≤ pairWeightedSize w f+pairWeightedSize w g := by
  have hh:=pairWeightedSize_neg_add hb hw (-f) g
  have he:pairWeightedSize w (-f)=pairWeightedSize w f:=by
    dsimp only [pairWeightedSize,closedWeightedSize]
    apply congrArg₂ (·+·)
    · unfold starGauge
      congr 1
      apply Set.image_congr
      intro x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),Prod.fst_neg,
        BoundedContinuousFunction.neg_apply,abs_neg]
    · unfold starGauge
      congr 1
      apply Set.image_congr
      intro x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),Prod.snd_neg,
        BoundedContinuousFunction.neg_apply,abs_neg]
  simpa only [neg_neg,he] using hh

end RadialPower.NonlinearFixedPoint
namespace RadialPower.LinearInverse.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

def sharpDifferenceU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) : closure Ω →ᵇ ℝ :=
  closedContinuousDatum hb (fun x=>d.sharpPotentialU z x-d.potentialU x)
    ((d.sharpPotentialU_continuous z).sub
      ((d.sumV_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hp]))).const_mul d.p))

def sharpDifferenceV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) : closure Ω →ᵇ ℝ :=
  closedContinuousDatum hb (fun x=>d.sharpPotentialV z x-d.potentialV x)
    ((d.sharpPotentialV_continuous z).sub
      ((d.sumU_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hq]))).const_mul (d.κ*d.p)))

def sharpDifferenceOperator (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :=
  coupledPotentialMultiplier (d.sharpDifferenceU z) (d.sharpDifferenceV z)

theorem sharpDifferenceOperator_apply (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (x:closure Ω) :
    (d.sharpDifferenceOperator z f).1 x=(d.sharpPotentialU z x-d.potentialU x)*f.2 x ∧
    (d.sharpDifferenceOperator z f).2 x=(d.sharpPotentialV z x-d.potentialV x)*f.1 x :=
  ⟨rfl,rfl⟩

theorem sharpDifferenceOperator_weighted (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) {w:E→ℝ} {D:ℝ} (hD:0 ≤ D)
    (hw:∀x∈Ω,0 < w x)
    (hd:∀x∈Ω,|d.sharpPotentialU z x-d.potentialU x|+
      |d.sharpPotentialV z x-d.potentialV x| ≤ D*w x)
    (f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    pairWeightedSize w (d.sharpDifferenceOperator z f) ≤ 2*D*‖f‖ :=
  coupledPotentialMultiplier_weighted _ _ hD hw hd f

end RadialPower.LinearInverse.ActualLinearBackground
