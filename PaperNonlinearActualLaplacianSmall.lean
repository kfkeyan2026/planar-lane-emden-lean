import PaperNonlinearLaplacianWeight
import PaperNonlinearClosedSolutionCorrection
import PaperNonlinearCorrectedClassical
import NonlinearWeightedSize
import NonlinearExponentialSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For the genuine nonlinear solution, the actual residual and nonlinear
remainder estimates imply a small weighted literal Laplacian. Interior C2
regularity is derived from its nonlinear Poisson equations. All constants
precede the background, correction and common multiplier. -/
theorem actual_nonlinear_laplacian_small {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM:0 < M) (hCc:0 ≤ Cc) :
    ∃P D:ℝ,0 < P ∧ 0 < D ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ContDiffOn ℝ 2 (closedDatumExtension z.1) Ω ∧
      ContDiffOn ℝ 2 (closedDatumExtension z.2) Ω ∧
      ∀x∈Ω,|Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) x|+
        |Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) x| ≤
        D*a*residualWeight σ
          (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ x := by
  have hm2:2 < m:=by linarith
  obtain ⟨PP,CP,hPP,hCP,hPot⟩:=actual_background_potential_weight
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hm.le hρ hH hCg hCr hK hinside
  obtain ⟨PN,CN,hPN,hCN,hNon⟩:=actual_nonlinear_remainder_bounds (C₀:=1)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hm.le hρ hH hCg hCr (by norm_num) hK hinside
  obtain ⟨PR,CR,hPR,hCR,hRes⟩:=uniform_actual_residual_bound
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hσ.le hη hη1 hηm hρ hH hCg hCr hK hinside hsep
  obtain ⟨PT,hPT,hThreshold⟩:=actual_concentration_contraction_threshold
    (M:=2*M) (D:=0) (C₀:=1) hk₀ hk hη (by positivity) (by norm_num) (by norm_num)
  let D:=2*CP*M+CR+2*CN*M+512*Cc+1
  refine ⟨PP+PN+PR+PT,D,by positivity,by dsimp [D]; positivity,?_⟩
  intro d hd z c a F hs hz hc
  have hpP:PP ≤ d.p:=by linarith
  have hpN:PN ≤ d.p:=by linarith
  have hpR:PR ≤ d.p:=by linarith
  have hpT:PT ≤ d.p:=by linarith
  have hp:0 < d.p:=by linarith [d.hp]
  have ha:0 < a:=Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hrad:2*M*a ≤ 1/d.p:=(hThreshold d.p d.κ hpT d.hκ).2.1
  have hzsum:‖z.1‖+‖z.2‖ ≤ 2*M*a:=by
    have h1:=norm_fst_le z
    have h2:=norm_snd_le z
    linarith
  have hzs:‖z.1‖+‖z.2‖ ≤ max (2*M) Cc*a:=
    hzsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le)
  have hcs:(∑j,|c j|) ≤ max (2*M) Cc*a/d.p:=
    hc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le) hp.le)
  let correction:=closedSolutionCorrection d hχ.continuous z c hs hzs hcs
  have hC2:=actual_nonlinear_correction_interior_C2 hχ hnear correction
  have hu:ContDiffOn ℝ 2 (closedDatumExtension z.1) Ω:=hC2.1
  have hv:ContDiffOn ℝ 2 (closedDatumExtension z.2) Ω:=hC2.2
  let w:E→ℝ:=residualWeight σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
  have hw:∀x∈Ω,1 ≤ w x:=fun x _=>(residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1
  have hNL:NonlinearRemainderEstimates Ω w (closedDatumExtension d.closedV)
      (closedDatumExtension d.closedU) d.p (d.κ*d.p) CN 1:=
    d.nonlinear_closed_estimates (hNon d hpN).2.2
  have hR:pairWeightedSize w d.closedResidual ≤ CR*a/d.p:=by
    rw [d.closedResidual_size]
    exact ((hRes d.p d.κ hpR d.hκ).2.2 d.hp d.hq d.ξ d.hξ d.z d.hz
      d.RU d.RV d.hspec d.hmatch (fun i x hx=>⟨d.herr i x hx,d.hrem i x hx⟩)).2.2
  have hforce:pairWeightedSize w F ≤ CR*a/d.p+4*CN*d.p*(M*a)^2:=
    closed_nonlinear_total_forcing hb hw d.hp d.hq hCN.le d.closedV d.closedU hNL
      (mul_pos hM ha) (by simpa only [mul_assoc] using hrad) d.closedResidual z hR hz
  have hscale:(2*M*a)*d.p ≤ 1:=(le_div_iff₀ hp).mp hrad
  have hquad:4*CN*d.p*(M*a)^2 ≤ 2*CN*M*a:=by
    have hh:=mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ 2*CN*M*a)
    nlinarith only [hh]
  have hres:CR*a/d.p ≤ CR*a:= (div_le_iff₀ hp).mpr (by
    have hh:=mul_le_mul_of_nonneg_left d.hp.le (by positivity : 0 ≤ CR*a)
    simpa only [mul_one] using hh)
  have hcs':(∑j,|c j|) ≤ Cc*a:=hc.trans ((div_le_iff₀ hp).mpr (by
    have hh:=mul_le_mul_of_nonneg_left d.hp.le (mul_nonneg hCc ha.le)
    simpa only [mul_one] using hh))
  have hsource:d.forcingSize σ (closedDatumExtension F.1) (closedDatumExtension F.2) ≤
      (CR+2*CN*M)*a:=by
    change pairWeightedSize w F ≤ _
    nlinarith only [hforce,hquad,hres]
  have hub:∀x∈Ω,|closedDatumExtension z.1 x|+|closedDatumExtension z.2 x| ≤ 2*M*a:=by
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx),
      closedDatumExtension_apply _ x (subset_closure hx)]
    exact (add_le_add (z.1.norm_coe_le_norm _) (z.2.norm_coe_le_norm _)).trans hzsum
  have hLap:=actual_solution_laplacian_weight d hχ.continuous hχb hσ2
    (by positivity : 0 ≤ 2*M*a)
    (closedDatumExtension F.1).continuous.continuousOn
    (closedDatumExtension F.2).continuous.continuousOn hs hu hv hub (hPot d hpP)
  refine ⟨hu,hv,?_⟩
  intro x hx
  apply (hLap x hx).trans
  apply mul_le_mul_of_nonneg_right _ (zero_lt_one.trans_le (hw x hx)).le
  dsimp only [D]
  nlinarith only [hsource,hcs',ha]

end PlanarArxiv.Construction
