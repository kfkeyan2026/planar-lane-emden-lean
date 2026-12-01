import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualCanonicalCircle
import ReducedCanonicalOuterCoefficientBounds
import NonlinearClosedData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_corrected_circle_values {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr η M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hρ:0 < ρ) (hH:0 ≤ H) (hη:0 < η) (hM:0 < M)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P D:ℝ,0 < P ∧ 0 < D ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→
      ∀i:Fin N,∀θ:ℝ,let x:=d.ξ i+(3*ρ) • circleNormal θ
      |d.sumU x+closedDatumExtension z.1 x| ≤ D/d.p ∧
      |d.sumV x+closedDatumExtension z.2 x| ≤ D/d.p := by
  obtain ⟨P₀,D₀,hP₀,hD₀,hProj⟩:=uniform_actual_projected_circle_C1
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hinside hsep
  obtain ⟨P₁,D₁,hP₁,hD₁,hCoef⟩:=actual_background_outer_coefficients_uniform_log_rate
    (Cg:=Cg) (Cr:=Cr) (ρ:=ρ) (K:=K) hΩ hb hgraph hJ hk₀ hk hH
  obtain ⟨B,hB,hGreen⟩:=canonical_green_testing_circles_uniform_C1 hΩ hb hgraph hK hρ hinside hsep
  obtain ⟨L,b,hL,_hb,hCanon⟩:=canonical_outer_coefficients_uniform_bounds hk₀ hk
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=by dsimp [lam0]; have :=hk₀.trans_le hk; positivity
  let Q:ℝ:=(1/(lam0*(η/2)))^2
  have hQ:0 < Q:=by dsimp [Q]; positivity
  let D:ℝ:=1+D₀+(N:ℝ)*(D₁+L)*B+M*Q
  refine ⟨P₀+P₁,D,by positivity,by dsimp [D]; positivity,?_⟩
  intro d hd z hz i θ x
  have hp:0 < d.p:=by linarith [d.hp]
  have hκ:0 < d.κ:=hk₀.trans_le d.hκ.1
  have hlamd:0 < concentrationRate d.κ:=by
    have :=(concentrationRate_compact_bounds hk₀ d.hκ).2.1
    exact hlam.trans_le this
  let ε:ℝ:=Real.exp (-(d.p*concentrationRate d.κ))
  have hε:0 < ε:=Real.exp_pos _
  have hε1:ε ≤ 1:=Real.exp_le_one_iff.mpr (by nlinarith)
  have hepow:ε^(m-2) ≤ 1:=Real.rpow_le_one hε.le hε1 (by linarith)
  have hq:(1+Real.log d.p)/d.p ≤ 1:=by
    apply (div_le_one hp).mpr
    have :=Real.log_le_sub_one_of_pos hp
    linarith
  let AU:=fun j=>d.p*(2*Real.pi*amplitudeU d.p (d.κ*d.p)
    (d.p*concentrationRate d.κ+(d.z j).1)*massA (matchedProfile d.p d.κ (d.z j).2 d.hp d.hq)/(d.κ*d.p))
  let AV:=fun j=>d.p*(2*Real.pi*amplitudeV d.p (d.κ*d.p)
    (d.p*concentrationRate d.κ+(d.z j).1)*massB (matchedProfile d.p d.κ (d.z j).2 d.hp d.hq)/d.p)
  have hcoeff (j:Fin N):|AU j| ≤ D₁+L ∧ |AV j| ≤ D₁+L:=by
    have hc:=hCoef d (by linarith) j
    change |AU j-canonicalOuterCoefficientU d.κ|+|AV j-canonicalOuterCoefficientV d.κ| ≤ _ at hc
    have hc1:D₁*(1+Real.log d.p)/d.p ≤ D₁:=by
      simpa only [mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hq hD₁.le
    have hca:=(hCanon d.κ d.hκ).1
    have hu:=abs_sub_le (AU j) (canonicalOuterCoefficientU d.κ) 0
    have hv:=abs_sub_le (AV j) (canonicalOuterCoefficientV d.κ) 0
    simp only [sub_zero] at hu hv
    constructor <;> linarith [abs_nonneg (AU j-canonicalOuterCoefficientU d.κ),
      abs_nonneg (AV j-canonicalOuterCoefficientV d.κ),abs_nonneg (canonicalOuterCoefficientU d.κ),
      abs_nonneg (canonicalOuterCoefficientV d.κ)]
  have hsum (a:Fin N→ℝ) (ha:∀j,|a j| ≤ D₁+L):
      |∑j,a j*canonicalGreen hΩ hb hgraph (x,d.ξ j)| ≤ (N:ℝ)*(D₁+L)*B:=by
    calc
      _ ≤ ∑j,|a j*canonicalGreen hΩ hb hgraph (x,d.ξ j)|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑j,(D₁+L)*B:=by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (ha j) (hGreen d.ξ d.hξ i j θ).2.1 (abs_nonneg _) (by positivity)
      _ = _:=by simp [mul_assoc]
  have hsU:=hsum AU (fun j=>(hcoeff j).1)
  have hsV:=hsum AV (fun j=>(hcoeff j).2)
  have he:=(hProj d (by linarith) i θ).2.2
  have he0:D₀*ε^(m-2) ≤ D₀:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hepow hD₀.le
  have hU:|d.p*d.sumU x| ≤ D₀+(N:ℝ)*(D₁+L)*B:=by
    have ht:=abs_sub_le (d.p*d.sumU x) (∑j,AU j*canonicalGreen hΩ hb hgraph (x,d.ξ j)) 0
    simp only [sub_zero] at ht
    linarith [abs_nonneg ((fun y=>d.p*d.sumV y-∑j,AV j*canonicalGreen hΩ hb hgraph (y,d.ξ j)) x),
      norm_nonneg (fderiv ℝ (fun y=>d.p*d.sumU y-∑j,AU j*canonicalGreen hΩ hb hgraph (y,d.ξ j)) x),
      norm_nonneg (fderiv ℝ (fun y=>d.p*d.sumV y-∑j,AV j*canonicalGreen hΩ hb hgraph (y,d.ξ j)) x)]
  have hV:|d.p*d.sumV x| ≤ D₀+(N:ℝ)*(D₁+L)*B:=by
    have ht:=abs_sub_le (d.p*d.sumV x) (∑j,AV j*canonicalGreen hΩ hb hgraph (x,d.ξ j)) 0
    simp only [sub_zero] at ht
    linarith [abs_nonneg ((fun y=>d.p*d.sumU y-∑j,AU j*canonicalGreen hΩ hb hgraph (y,d.ξ j)) x),
      norm_nonneg (fderiv ℝ (fun y=>d.p*d.sumU y-∑j,AU j*canonicalGreen hΩ hb hgraph (y,d.ξ j)) x),
      norm_nonneg (fderiv ℝ (fun y=>d.p*d.sumV y-∑j,AV j*canonicalGreen hΩ hb hgraph (y,d.ξ j)) x)]
  have hx:x∈Ω:=by
    apply hinside d.ξ d.hξ i
    simp only [x,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      circleNormal_norm,mul_one,abs_of_pos (by positivity : 0 < 3*ρ)]
    linarith
  have hz₁:|closedDatumExtension z.1 x| ≤ M*ε^η:=by
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (z.1.norm_coe_le_norm _).trans ((norm_fst_le z).trans hz)
  have hz₂:|closedDatumExtension z.2 x| ≤ M*ε^η:=by
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (z.2.norm_coe_le_norm _).trans ((norm_snd_le z).trans hz)
  have hexp:=scaled_exponential_power_reciprocal hp hlam
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 hη
  change d.p*ε^η ≤ Q/d.p at hexp
  have hsmall:d.p*(M*ε^η) ≤ M*Q:=by
    have hh:=mul_le_mul_of_nonneg_left (hexp.trans (div_le_self hQ.le d.hp.le)) hM.le
    nlinarith
  have hbnd (f t:ℝ) (hf:|d.p*f| ≤ D₀+(N:ℝ)*(D₁+L)*B) (ht:|t| ≤ M*ε^η):
      |f+t| ≤ D/d.p:=by
    apply (le_div_iff₀ hp).mpr
    rw [abs_mul,abs_of_pos hp] at hf
    have hadd:=mul_le_mul_of_nonneg_right (abs_add_le f t) hp.le
    have ht':=mul_le_mul_of_nonneg_left ht hp.le
    dsimp only [D]
    nlinarith
  exact ⟨hbnd _ _ hU hz₁,hbnd _ _ hV hz₂⟩

end PlanarArxiv.Construction
