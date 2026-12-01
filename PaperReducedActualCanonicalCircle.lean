import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedCanonicalCircleBounds
import PaperReducedActualOuterCircleC1
import PaperReducedActualOuterCoefficientRate
import ReducedFiniteC1Perturbation
import PaperReducedActualCorrectionGramDecay
import PaperReducedCanonicalGreenPole

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual normalized projected fields approach the manuscript's canonical
Green fields on all fixed circles, with the true common logarithmic rate. -/
theorem actual_projected_canonical_circle_gradient {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hρ:0 < ρ) (hH:0 ≤ H)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀i:Fin N,∀θ:ℝ,let x:=d.ξ i+(3*ρ) • circleNormal θ
      let U:=fun y:E=>canonicalOuterCoefficientU d.κ*canonicalGreenSum hΩ hb hgraph d.ξ y
      let V:=fun y:E=>canonicalOuterCoefficientV d.κ*canonicalGreenSum hΩ hb hgraph d.ξ y
      ContDiffAt ℝ 1 (fun y=>d.p*d.sumU y) x ∧
      ContDiffAt ℝ 1 (fun y=>d.p*d.sumV y) x ∧
      ContDiffAt ℝ 1 U x ∧ ContDiffAt ℝ 1 V x ∧
      ‖DeGiorgi.smoothGradField (fun y=>d.p*d.sumU y) x-DeGiorgi.smoothGradField U x‖+
      ‖DeGiorgi.smoothGradField (fun y=>d.p*d.sumV y) x-DeGiorgi.smoothGradField V x‖
         ≤ C*(1+Real.log d.p)/d.p := by
  obtain ⟨P₀,D₀,hP₀,hD₀,hProj⟩ := uniform_actual_projected_circle_C1
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hinside hsep
  obtain ⟨P₁,D₁,hP₁,hD₁,hCoef⟩ := actual_background_outer_coefficients_uniform_log_rate
    (Cg:=Cg) (Cr:=Cr) (ρ:=ρ) (K:=K) hΩ hb hgraph hJ hk₀ hk hH
  obtain ⟨B,hB,hGreen⟩ := canonical_green_testing_circles_uniform_C1
    hΩ hb hgraph hK hρ hinside hsep
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=by dsimp [lam0]; have :=hk₀.trans_le hk; positivity
  let Q:ℝ:=(1/(lam0*((m-2)/2)))^2
  have hQ:0 < Q:=by

    have hm0:0 < m-2:=by linarith

    dsimp only [Q]

    positivity
  let C:=1+2*D₀*Q+2*(N:ℝ)*D₁*B
  refine ⟨P₀+P₁,C,by positivity,by dsimp [C]; positivity,?_⟩
  intro d hd i θ x U V
  let G:=fun j y=>canonicalGreen hΩ hb hgraph (y,d.ξ j)
  let AU:=fun j=>d.p*(2*Real.pi*amplitudeU d.p (d.κ*d.p)
    (d.p*concentrationRate d.κ+(d.z j).1)*
    massA (matchedProfile d.p d.κ (d.z j).2 d.hp d.hq)/(d.κ*d.p))
  let AV:=fun j=>d.p*(2*Real.pi*amplitudeV d.p (d.κ*d.p)
    (d.p*concentrationRate d.κ+(d.z j).1)*
    massB (matchedProfile d.p d.κ (d.z j).2 d.hp d.hq)/d.p)
  let q:ℝ:=(1+Real.log d.p)/d.p
  have hp:0 < d.p:=by linarith [d.hp]
  have hq:0 ≤ q:=by dsimp [q]; have :=Real.log_nonneg d.hp.le; positivity
  have hco (j:Fin N):|AU j-canonicalOuterCoefficientU d.κ|+
      |AV j-canonicalOuterCoefficientV d.κ| ≤ D₁*q:=by
    simpa only [AU,AV,q,mul_div_assoc] using hCoef d (by linarith) j
  have hG (j:Fin N):ContDiffAt ℝ 1 (G j) x := (hGreen d.ξ d.hξ i j θ).1
  have hGb (j:Fin N):‖fderiv ℝ (G j) x‖ ≤ B := (hGreen d.ξ d.hξ i j θ).2.2
  obtain ⟨hAU,hU,hEU⟩:=finite_coefficient_derivative_error G AU
    (canonicalOuterCoefficientU d.κ) (mul_nonneg hD₁.le hq) hB.le hG hGb
    (fun j=>(le_add_of_nonneg_right (abs_nonneg _)).trans (hco j))
  obtain ⟨hAV,hV,hEV⟩:=finite_coefficient_derivative_error G AV
    (canonicalOuterCoefficientV d.κ) (mul_nonneg hD₁.le hq) hB.le hG hGb
    (fun j=>(le_add_of_nonneg_left (abs_nonneg _)).trans (hco j))
  obtain ⟨heU,heV,he⟩:=hProj d (by linarith) i θ
  let ε:ℝ:=(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)
  have hε:0 ≤ ε:=Real.rpow_nonneg (Real.exp_pos _).le _
  have heUbound:‖fderiv ℝ (fun y=>d.p*d.sumU y-∑j,AU j*G j y) x‖ ≤ D₀*ε:=by
    have hh : (0:ℝ) ≤ |(fun y=>d.p*d.sumU y-∑j,AU j*G j y) x| +
        |(fun y=>d.p*d.sumV y-∑j,AV j*G j y) x| := by positivity
    exact ((le_add_of_nonneg_left hh).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans he
  have heVbound:‖fderiv ℝ (fun y=>d.p*d.sumV y-∑j,AV j*G j y) x‖ ≤ D₀*ε:=by
    exact (le_add_of_nonneg_left (by positivity)).trans he
  obtain ⟨hu,hbu⟩:=derivative_error_triangle heU hAU hU heUbound hEU
  obtain ⟨hv,hbv⟩:=derivative_error_triangle heV hAV hV heVbound hEV
  have hexp:=scaled_exponential_power_reciprocal hp hlam
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (show 0 < m-2 by linarith)
  change d.p*ε ≤ Q/d.p at hexp
  have heq:ε ≤ Q*q:=by
    have hlog:=Real.log_nonneg d.hp.le
    have he1:ε ≤ d.p*ε:=by nlinarith [d.hp]
    have he2:Q/d.p ≤ Q*q:=by
      dsimp only [q]
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hp.le
      nlinarith
    exact he1.trans (hexp.trans he2)
  refine ⟨hu,hv,hU,hV,?_⟩
  rw [mul_div_assoc]

  change _ ≤ C*q
  have heD:=mul_le_mul_of_nonneg_left heq hD₀.le
  change ‖DeGiorgi.smoothGradField (fun y=>d.p*d.sumU y) x-DeGiorgi.smoothGradField U x‖ ≤ 
    D₀*ε+(N:ℝ)*(D₁*q)*B at hbu
  change ‖DeGiorgi.smoothGradField (fun y=>d.p*d.sumV y) x-DeGiorgi.smoothGradField V x‖ ≤ 
    D₀*ε+(N:ℝ)*(D₁*q)*B at hbv
  dsimp only [C]
  nlinarith

end PlanarArxiv.Construction
