import PaperNonlinearResidualRescaleIdentity
import PaperNonlinearOtherBubbleSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric MeasureTheory InnerProductSpace RadialShooting
open scoped Topology ContDiff ENNReal BigOperators
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal residuals of the same projected background, including every
other bubble, have small actual weak derivatives through order two after
the manuscript's affine rescaling. No source Sobolev bound is assumed. -/
theorem uniform_actual_residual_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr R η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hR:0<R) (hη:0<η) (hη1:η≤1) (hηm:η ≤ m-2) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      let ε:=Real.exp (-(d.p*concentrationRate d.κ))
      HasActualW22Bound (fun y=>δ^2*d.residualU (d.ξ i+δ•y))
        (ball (0:E) (2*R)) (C*ε^η) ∧
      HasActualW22Bound (fun y=>δ^2*d.residualV (d.ξ i+δ•y))
        (ball (0:E) (2*R)) (C*ε^η) := by
  obtain ⟨PN,CN,hPN,hCN,hNormalized⟩ := uniform_actual_normalized_residual_w22
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR hη hη1 hηm
  obtain ⟨PO,CO,hPO,hCO,hOther⟩ := uniform_actual_other_bubble_source_w22
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  obtain ⟨PE,CE,hPE,_hCE,hError⟩ := uniform_normalized_background_error_jets
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  obtain ⟨PA,DA,CA,hPA,_hDA,hCA,hAmp⟩ := actual_amplitudes_uniform_prefactors hk₀ hk
    (M:=1/2) (by norm_num) hH
  refine ⟨PN+PO+PE+PA+2,CO+CA*CN,by positivity,by positivity,?_⟩
  intro d hp i δ ε
  have hp1:1≤d.p := by linarith
  have hp0:0<d.p := by linarith
  have hrate:0≤concentrationRate d.κ :=
    (concentrationRate_compact_bounds hk₀ d.hκ).1.le.trans (concentrationRate_compact_bounds hk₀ d.hκ).2.1
  have heps:0<ε := Real.exp_pos _
  have heps1:ε≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hea:0≤ε^η := (Real.rpow_pos_of_pos heps _).le
  have hepsm:ε^(m-2)≤ε^η := Real.rpow_le_rpow_of_exponent_ge heps heps1 hηm
  let L:=d.p*concentrationRate d.κ+(d.z i).1
  let A:=amplitudeU d.p (d.κ*d.p) L
  let B:=amplitudeV d.p (d.κ*d.p) L
  let eU:=fun y:E=>(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
  let eV:=fun y:E=>(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
  let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
  let f:=fun y:E=>δ^2*∑j∈Finset.univ.erase i,
    (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^d.p
  let g:=fun y:E=>δ^2*∑j∈Finset.univ.erase i,
    (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^(d.κ*d.p)
  obtain ⟨hNV,hNU⟩ := hNormalized d (by linarith) i
  obtain ⟨wf,wfd,wg,wgd,hw⟩ := hOther d (by linarith) i
  have hF:HasActualW22Bound f (ball (0:E) (2*R)) (CO*ε^η) :=
    ⟨wf,wfd,((le_add_of_nonneg_right (w22Size_nonneg wg wgd)).trans hw).trans
      (mul_le_mul_of_nonneg_left hepsm hCO.le)⟩
  have hG:HasActualW22Bound g (ball (0:E) (2*R)) (CO*ε^η) :=
    ⟨wg,wgd,((le_add_of_nonneg_left (w22Size_nonneg wf wfd)).trans hw).trans
      (mul_le_mul_of_nonneg_left hepsm hCO.le)⟩
  obtain ⟨_,_,hA,hB,_,_,hAc,hBc⟩ := hAmp d.p d.κ (concentrationRate d.κ) (d.z i).1
    (by linarith) d.hκ (concentrationRate_compact_bounds hk₀ d.hκ).2.2 (d.hz i).1
  have hAC:A/(d.κ*d.p)≤CA := hAc.trans ((div_le_self hCA.le hp1))
  have hBC:B/d.p≤CA := hBc.trans ((div_le_self hCA.le hp1))
  have hAq:0≤A/(d.κ*d.p) := div_nonneg hA.le (by linarith [d.hq])
  have hBp:0≤B/d.p := div_nonneg hB.le hp0.le
  have hNV' := (hNV.smul (A/(d.κ*d.p))).mono (show |A/(d.κ*d.p)| *(CN*ε^η)≤CA*CN*ε^η by
    rw [abs_of_nonneg hAq]
    nlinarith only [mul_le_mul_of_nonneg_right hAC (mul_nonneg hCN.le hea)])
  have hNU' := (hNU.smul (B/d.p)).mono (show |B/d.p| *(CN*ε^η)≤CA*CN*ε^η by
    rw [abs_of_nonneg hBp]
    nlinarith only [mul_le_mul_of_nonneg_right hBC (mul_nonneg hCN.le hea)])
  obtain ⟨_,_,hmap,_,_,_⟩ := hError d (by linarith) i
  constructor
  · apply ((hF.sub hNV').mono (by ring_nf; exact le_rfl)).congr isOpen_ball
    intro y hy
    exact (d.actual_rescaled_residual_identity i y (hmap hy)).1.symm
  · apply ((hG.sub hNU').mono (by ring_nf; exact le_rfl)).congr isOpen_ball
    intro y hy
    exact (d.actual_rescaled_residual_identity i y (hmap hy)).2.symm

end PlanarArxiv.Construction

