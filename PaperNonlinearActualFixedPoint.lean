import PaperNonlinearClosedBackground
import PaperNonlinearActualInverseMap
import NonlinearUniformWeightedFixedPoint
import NonlinearWeightedSize
import NonlinearMultiplierSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual residual, actual projected backgrounds and actual same inverse
are now inserted into the weighted Banach construction. Existence of the
correction or of a bounded inverse is not supplied as a premise. -/
theorem actual_background_nonlinear_fixed_point {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P M C:ℝ,0 < P ∧ 0 < M ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p →
      ∃S:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
      ∃z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      ‖z‖ ≤ M*a ∧ ‖z.1‖+‖z.2‖ ≤ 2*M*a ∧ 2*M*a ≤ 1/d.p ∧
      (S F).1=z ∧
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) (S F).2 ∧
      ContDiffOn ℝ 1 (closedDatumExtension z.1) (closure Ω) ∧
      ContDiffOn ℝ 1 (closedDatumExtension z.2) (closure Ω) ∧
      EqOn (closedDatumExtension z.1) (fun _=>0) (frontier Ω) ∧
      EqOn (closedDatumExtension z.2) (fun _=>0) (frontier Ω) ∧
      (∑j,|(S F).2 j|) ≤ C*a/d.p ∧
      ∀z',‖z'‖ ≤ M*a →
        (S (-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z')).1=z' → z'=z := by
  have hm2:2 < m:=by linarith
  obtain ⟨PL,CL,hPL,hCL,hInv⟩:=actual_closed_inverse_weighted_bound hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr
    hK hinside hsep hσ hσ2 hη hη1 (by linarith : η < m-2) hχb hχ hnear hcut
  obtain ⟨PN,CN,_hPN,hCN,hNon⟩:=actual_nonlinear_remainder_bounds (C₀:=1)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hm.le hρ hH hCg hCr (by norm_num) hK hinside
  obtain ⟨PR,CR,_hPR,hCR,hRes⟩:=uniform_actual_residual_bound
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hσ.le hη hη1 hηm hρ hH hCg hCr hK hinside hsep
  obtain ⟨PF,M,_hPF,hM,hFix⟩:=uniform_closed_weighted_fixed_point (C₀:=1)
    hk₀ hk hη (by norm_num) hCL.le hCR.le hCN.le
  obtain ⟨PC,C,_hPC,hC,hMul⟩:=uniform_nonlinear_multiplier_smallness
    hk₀ hk hη hCR.le hCN.le hM.le hCL.le
  refine ⟨max (max PL (max PN (max PR PF))) PC,M,C,
    (hPL.trans_le (le_max_left _ _)).trans_le (le_max_left _ _),hM,hC,?_⟩
  intro d hdp'
  have hdp:max PL (max PN (max PR PF)) ≤ d.p:=(le_max_left _ _).trans hdp'
  have hdC:PC ≤ d.p:=(le_max_right _ _).trans hdp'
  have hdL:PL ≤ d.p:=(le_max_left _ _).trans hdp
  have hdN:PN ≤ d.p:=(le_max_left _ _).trans ((le_max_right _ _).trans hdp)
  have hdR:PR ≤ d.p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hdp))
  have hdF:PF ≤ d.p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hdp))
  obtain ⟨S,L,hLdef,hSol⟩:=hInv d hdL
  let w:E→ℝ:=residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
  have hNL:NonlinearRemainderEstimates Ω w (closedDatumExtension d.closedV)
      (closedDatumExtension d.closedU) d.p (d.κ*d.p) CN 1:=
    d.nonlinear_closed_estimates (hNon d hdN).2.2
  have hR:pairWeightedSize w d.closedResidual ≤ CR*(Real.exp (-(d.p*concentrationRate d.κ)))^η/d.p := by
    rw [d.closedResidual_size]
    exact ((hRes d.p d.κ hdR d.hκ).2.2 d.hp d.hq d.ξ d.hξ d.z d.hz d.RU d.RV d.hspec d.hmatch
      (fun i x hx=>⟨d.herr i x hx,d.hrem i x hx⟩)).2.2
  have hL:∀f,‖L f‖ ≤ CL*d.p*pairWeightedSize w f:=fun f=>(hSol f).2.2.2.2.2.2.1
  obtain ⟨hrad,hFixD⟩:=hFix d.p d.κ hdF d.hκ d.hp d.hq
  obtain ⟨z,hz,hzsum,hfix,hunique⟩:=hFixD Ω hb w d.closedV d.closedU hNL L d.closedResidual hL hR
  let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
  have hf:L F=z:=hfix
  have hs:(S F).1=z:=by
    rw [hLdef] at hf
    exact hf
  obtain ⟨hsol,hu,hv,huz,hvz,_hsize,_hn,hc,_hunique⟩:=hSol F
  rw [hf] at hsol hu hv huz hvz hc
  let a:ℝ:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
  have ha:0 < a:=Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hw:∀x∈Ω,1 ≤ w x:=fun x _=>(residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1
  have hforce:pairWeightedSize w F ≤ CR*a/d.p+4*CN*d.p*M^2*a^2 := by
    have hh:=closed_nonlinear_total_forcing hb hw d.hp d.hq hCN.le d.closedV d.closedU hNL
      (mul_pos hM ha) (by simpa only [mul_assoc] using hrad) d.closedResidual z hR hz
    simpa only [mul_pow,mul_assoc] using hh
  have hc':(∑j,|(S F).2 j|) ≤ C*a/d.p:=
    hMul d.p d.κ hdC d.hκ _ _ _ hforce hzsum hc
  refine ⟨S,z,hz,hzsum,hrad,hs,hsol,hu,hv,huz,hvz,hc',?_⟩
  intro z' hz' hzf
  apply hunique z' hz'
  rw [hLdef]
  exact hzf

end PlanarArxiv.Construction
