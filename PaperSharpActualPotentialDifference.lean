import SharpActualPotentialDifference
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import PaperNonlinearClosedBackground
import NonlinearExponentialSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric
open scoped BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

/-- The literal corrected first potential acts on the second component. -/
def sharpPotentialU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (x:E) : ℝ :=
  d.p*(max (d.sumV x+closedDatumExtension z.2 x) 0)^(d.p-1)

def sharpPotentialV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (x:E) : ℝ :=
  (d.κ*d.p)*(max (d.sumU x+closedDatumExtension z.1 x) 0)^(d.κ*d.p-1)

theorem sharpPotentialU_continuous (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    ContinuousOn (d.sharpPotentialU z) (closure Ω) := by
  intro x hx
  exact (((d.sumV_continuous x hx).add
    ((closedDatumExtension z.2).continuous.continuousWithinAt)).max
    continuousWithinAt_const).rpow_const (Or.inr (by linarith [d.hp])) |>.const_mul d.p

theorem sharpPotentialV_continuous (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    ContinuousOn (d.sharpPotentialV z) (closure Ω) := by
  intro x hx
  exact (((d.sumU_continuous x hx).add
    ((closedDatumExtension z.1).continuous.continuousWithinAt)).max
    continuousWithinAt_const).rpow_const (Or.inr (by linarith [d.hq])) |>.const_mul (d.κ*d.p)

end PlanarArxiv.Construction.ActualLinearBackground
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual second derivatives along the entire correction segment imply the
literal manuscript potential difference. Constants precede all backgrounds
and corrections; no potential estimate or corrected inverse is assumed. -/
theorem actual_sharp_potential_difference {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hσm:2+σ ≤ m) (hρ:0 < ρ) (hH:0 ≤ H)
    (hCg:0 ≤ Cg) (hCr:0 ≤ Cr) (hη:0 < η) (hM:0 < M)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let w:=residualWeight σ
        (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
      ‖z‖ ≤ M*a→
      (∀x∈Ω,|d.sharpPotentialU z x-d.potentialU x|+
        |d.sharpPotentialV z x-d.potentialV x| ≤ C*d.p*a*w x) ∧
      starGauge Ω w (fun x=>d.sharpPotentialU z x-d.potentialU x)+
        starGauge Ω w (fun x=>d.sharpPotentialV z x-d.potentialV x) ≤ 2*C*d.p*a := by
  obtain ⟨P₁,D,hP₁,hD,hSecond⟩:=uniform_actual_second_derivative_bound (C₀:=1)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσm hρ hH hCg hCr (by norm_num) hK hinside
  obtain ⟨P₂,_hP₂,hSmall⟩:=actual_concentration_contraction_threshold
    (M:=M) (D:=0) (C₀:=1) hk₀ hk hη hM (by norm_num) (by norm_num)
  refine ⟨max P₁ P₂,2*D*M,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro d hd z a w hz
  obtain ⟨hp2,hq2,hSec⟩:=hSecond d.p d.κ ((le_max_left _ _).trans hd) d.hκ
  obtain ⟨ha,hRad,_⟩:=hSmall d.p d.κ ((le_max_right _ _).trans hd) d.hκ
  have hp0:0 < d.p:=by linarith [d.hp]
  have hw:∀x∈Ω,0 < w x:=fun x _=>lt_of_lt_of_le zero_lt_one
    (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1
  have hNon:=actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  have hPoint:∀x∈Ω,|d.sharpPotentialU z x-d.potentialU x|+
      |d.sharpPotentialV z x-d.potentialV x| ≤ (2*D*M)*d.p*a*w x:=by
    intro x hx
    have hv:|closedDatumExtension z.2 x| ≤ M*a:=by
      rw [closedDatumExtension_apply _ x (subset_closure hx)]
      exact ((z.2.norm_coe_le_norm _).trans (norm_snd_le z)).trans hz
    have hu:|closedDatumExtension z.1 x| ≤ M*a:=by
      rw [closedDatumExtension_apply _ x (subset_closure hx)]
      exact ((z.1.norm_coe_le_norm _).trans (norm_fst_le z)).trans hz
    have hS:=hSec d.hp d.hq d.ξ d.hξ d.z d.hz d.RU d.RV d.hspec d.hmatch
      (fun i y hy=>⟨d.herr i y hy,d.hrem i y hy⟩) x hx
    have hV:=bounded_shift_difference (show 0 ≤ 1/d.p by positivity)
      (positive_part_power_differentiable_twice hp2).2
      (fun t ht=>(le_add_of_nonneg_right (abs_nonneg _)).trans
        (hS t 0 ht (by simpa only [abs_zero] using (one_div_pos.mpr hp0).le)))
      (hv.trans hRad)
    have hU:=bounded_shift_difference (show 0 ≤ 1/d.p by positivity)
      (positive_part_power_differentiable_twice hq2).2
      (fun t ht=>(le_add_of_nonneg_left (abs_nonneg _)).trans
        (hS 0 t (by simpa only [abs_zero] using (one_div_pos.mpr hp0).le) ht))
      (hu.trans hRad)
    simp only [deriv_positive_part_power d.hp,deriv_positive_part_power d.hq,
      max_eq_left (hNon x (subset_closure hx)).2.1,
      max_eq_left (hNon x (subset_closure hx)).1] at hV hU
    change |d.p*(max (d.sumV x+closedDatumExtension z.2 x) 0)^(d.p-1)-
      d.p*(d.sumV x)^(d.p-1)|+
      |(d.κ*d.p)*(max (d.sumU x+closedDatumExtension z.1 x) 0)^(d.κ*d.p-1)-
      (d.κ*d.p)*(d.sumU x)^(d.κ*d.p-1)| ≤ _
    have hs:=add_le_add hV hU
    have hmultip:=mul_le_mul_of_nonneg_left (add_le_add hv hu)
      (mul_nonneg (mul_nonneg hD.le hp0.le) (hw x hx).le)
    dsimp only [ActualLinearBackground.sumV,ActualLinearBackground.sumU] at *
    nlinarith only [hs,hmultip]
  refine ⟨hPoint,?_⟩
  have hGauge:=(paired_starGauge_bound
    (show 0 ≤ (2*D*M)*d.p*a by positivity) hw
    (fun x hx=>(div_le_iff₀ (hw x hx)).mpr (hPoint x hx))).2.2
  nlinarith only [hGauge]

end PlanarArxiv.Construction
