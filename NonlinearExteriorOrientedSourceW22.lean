import NonlinearExteriorMultiplierW22
import NonlinearExteriorSourceIdentity
import NonlinearActualOrientedGraphPowerW22
import NonlinearExteriorCellSourcePullbackW22
import NonlinearGraphPowerW22
import NonlinearCorrectedGraphH2
import NonlinearClosedSolutionCorrection
import NonlinearCorrectedClassical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
  ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- All THREE literal correction-source terms have a genuine whole-half-plane W22 replacement; no source norm is an input. -/
theorem actual_exterior_oriented_correction_source_replacements {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (e:E ≃ₗᵢ[ℝ] E) (origin:E)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hηm:η ≤ m-2)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r)
    {τ : ℝ→ℝ} (hτ : ContDiff ℝ 2 τ) (hcτ : HasCompactSupport τ)
    {ηg ηb ζ : E→ℝ} (hηg : ContDiff ℝ (⊤ : ℕ∞) ηg) (hcηg : HasCompactSupport ηg)
    (hηb : ContDiff ℝ 1 ηb) (hcηb : HasCompactSupport ηb)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {D : Set E} (hD : IsOpen D) (hDS : D⊆euclideanGraphLift τ ⁻¹' ((Rigid.chart e origin) ⁻¹'Ω)) (hDH : D⊆HP)
    (hsupp : tsupport ηg∩HP⊆D) (hone : EqOn ηb (fun _=>1) D)
    (hζone : ∀x∈tsupport ηb,ζ (euclideanGraphLift τ x)=1)
    (hdom : ∀x∈tsupport ηg,x∈euclideanGraphLift τ ⁻¹' ((Rigid.chart e origin) ⁻¹'Ω)↔x∈HP) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      (∀x∈((Rigid.chart e origin) ⁻¹'Ω)∩tsupport ζ,∀i,r ≤ ‖Rigid.chart e origin x-d.ξ i‖)→
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c : Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c→
      ‖z‖ ≤ M*a→(∑j,|c j|) ≤ Cc*a/d.p→
      ∃RU RV:E → ℝ,HasActualW22Bound RU HP (C*a) ∧ HasActualW22Bound RV HP (C*a) ∧
      (∀y∈HP,ηg y=1→(∀j,r ≤ ‖Rigid.chart e origin (euclideanGraphLift τ y)-d.ξ j‖)→
        (max (d.sumV (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.2 (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^d.p-
          (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^d.p)+
          (∑j,c j*d.testingWeight χ j (Rigid.chart e origin (euclideanGraphLift τ y)))=RU y ∧
        (max (d.sumU (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.1 (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^(d.κ*d.p)-
          (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^(d.κ*d.p))+
          (∑j,c j*d.testingWeight χ j (Rigid.chart e origin (euclideanGraphLift τ y)))=RV y) := by
  obtain ⟨PP,CP,hPP,hCP,hPower⟩:=actual_corrected_exterior_oriented_graph_power_W22
    hΩ hb hgraph e origin hJ hk₀ hk hm hρ hH hK hinside hσ hσ2 hη hχb
    (hχ.of_le (by norm_num)) hnear hM hCc hr hη.le
    hτ hcτ hηg hcηg hηb hcηb hζ hcζ hD hDS hDH hsupp hone hζone hdom
  obtain ⟨PC,CC,hPC,hCC,hCell⟩:=actual_exterior_cell_source_pullback_w22
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hr hinside (hηg.of_le (by norm_cast)) hcηg ((Rigid.chart_contDiff e origin).comp (euclideanGraphLift_contDiff hτ))
  obtain ⟨CQ,hCQ,hQ⟩:=exterior_multiplier_pullback_w22_uniform (N:=N) hb hχ hnear hr
    (hηg.of_le (by norm_cast)) hcηg ((Rigid.chart_contDiff e origin).comp (euclideanGraphLift_contDiff hτ))
  obtain ⟨PS,hPS,hScale⟩:=actual_matching_scales_le_one hk₀ hk hH
  refine ⟨PP+PC+PS+2,CP+CC+CQ*Cc,by positivity,by positivity,?_⟩
  intro d hp hfar z c a F hs hz hc
  have hp1:1 ≤ d.p:=by linarith
  have hp0:0 < d.p:=by linarith
  let ε:=Real.exp (-(d.p*concentrationRate d.κ))
  have heps:0<ε:=Real.exp_pos _
  have hrate:=concentrationRate_compact_bounds hk₀ d.hκ
  have hrate0:0 ≤ concentrationRate d.κ:=hrate.1.le.trans hrate.2.1
  have heps1:ε ≤ 1:=Real.exp_le_one_iff.mpr (by nlinarith)
  have ha:0 ≤ a:=(Real.rpow_pos_of_pos heps _).le
  have hexp:Real.exp (-η*d.p) ≤ a:=by
    change Real.exp (-η*d.p) ≤ (Real.exp (-(d.p*concentrationRate d.κ)))^η
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left (hrate.2.2.trans (by norm_num : (1:ℝ)/2 ≤ 1)) (mul_nonneg hη.le hp0.le)
    nlinarith only [hh]
  have hmass:ε^(m-2) ≤ a:=Real.rpow_le_rpow_of_exponent_ge heps heps1 hηm
  obtain ⟨hPV,hPU⟩:=hPower d (by linarith) hfar z c hs hz hc
  obtain ⟨hCV,hCU,hCEq⟩:=hCell d (by linarith)
  let δ:=fun i:Fin N=>Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  have hδ(i:Fin N):0<δ i:=Real.exp_pos _
  have hδ1(i:Fin N):δ i ≤ 1:=hScale d.p d.κ (d.z i).1 (by linarith) d.hκ (d.hz i).1
  have hξ(i:Fin N):d.ξ i∈Ω:=hinside d.ξ d.hξ i (by simpa only [mem_ball,dist_self] using (show (0:ℝ)<4*ρ by positivity))
  obtain ⟨hQW,hQEq⟩:=hQ δ hδ hδ1 d.ξ hξ c
  let gV:=fun y:E=>(max (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg
    ((fun x=>d.sumV x+closedDatumExtension z.2 x)∘Rigid.chart e origin) y) 0)^d.p
  let gU:=fun y:E=>(max (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg
    ((fun x=>d.sumU x+closedDatumExtension z.1 x)∘Rigid.chart e origin) y) 0)^(d.κ*d.p)
  let fV:=fun y:E=>ηg y*(∑j:Fin N,exteriorCutoff (d.ξ j) r hr (Rigid.chart e origin (euclideanGraphLift τ y))*
    (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^d.p)
  let fU:=fun y:E=>ηg y*(∑j:Fin N,exteriorCutoff (d.ξ j) r hr (Rigid.chart e origin (euclideanGraphLift τ y))*
    (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^(d.κ*d.p))
  let W:=fun y:E=>ηg y*(∑j:Fin N×Fin 2,c j*exteriorTestingKernel χ r hr j.2 (δ j.1)
    (Rigid.chart e origin (euclideanGraphLift τ y)-d.ξ j.1))
  have hPV':HasActualW22Bound gV HP (CP*a):=hPV.mono (mul_le_mul_of_nonneg_left hexp hCP.le)
  have hPU':HasActualW22Bound gU HP (CP*a):=hPU.mono (mul_le_mul_of_nonneg_left hexp hCP.le)
  have hcell:CC*ε^(m-2)/d.p ≤ CC*a:=
    (div_le_self (mul_nonneg hCC.le (Real.rpow_nonneg heps.le _)) hp1).trans
      (mul_le_mul_of_nonneg_left hmass hCC.le)
  have hCV':HasActualW22Bound fV HP (CC*a):=hCV.mono hcell
  have hCU':HasActualW22Bound fU HP (CC*a):=hCU.mono hcell
  have hQ':HasActualW22Bound W HP (CQ*Cc*a):=hQW.mono (by
    have hh: (∑j,|c j|) ≤ Cc*a:=hc.trans (div_le_self (mul_nonneg hCc ha) hp1)
    calc CQ*(∑j,|c j|) ≤ CQ*(Cc*a):=mul_le_mul_of_nonneg_left hh hCQ.le
         _=_:=by ring)
  refine ⟨fun y=>gV y-fV y+W y,fun y=>gU y-fU y+W y,
    ((hPV'.sub hCV').add hQ').mono (by ring_nf;exact le_rfl),
    ((hPU'.sub hCU').add hQ').mono (by ring_nf;exact le_rfl),?_⟩
  intro y hy hyone hyfar
  have hys:y∈tsupport ηg:=subset_closure (by show ηg y≠0;rw [hyone];norm_num)
  have hyΩ:y∈euclideanGraphLift τ ⁻¹'((Rigid.chart e origin) ⁻¹'Ω):=(hdom y hys).mpr hy
  have heV:gV y=(max (d.sumV (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.2 (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^d.p:=by
    dsimp only [gV,graphCutoffProfile]
    simp only [indicator_of_mem hyΩ,hyone,one_mul,Function.comp_apply]
  have heU:gU y=(max (d.sumU (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.1 (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^(d.κ*d.p):=by
    dsimp only [gU,graphCutoffProfile]
    simp only [indicator_of_mem hyΩ,hyone,one_mul,Function.comp_apply]
  have heQ:W y=∑j,c j*d.testingWeight χ j (Rigid.chart e origin (euclideanGraphLift τ y)):=hQEq y hyone hyfar
  obtain ⟨heCV,heCU⟩:=hCEq y hyone hyfar
  constructor
  · change _=gV y-fV y+W y
    rw [heV,show fV y= _ from heCV,heQ]
    rfl
  · change _=gU y-fU y+W y
    rw [heU,show fU y= _ from heCU,heQ]
    rfl

end RadialPower.NonlinearFixedPoint




