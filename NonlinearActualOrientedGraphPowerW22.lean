import NonlinearGraphPowerW22
import NonlinearOrientedGraphH2
import ProjectionRigidPoisson
import NonlinearClosedSolutionCorrection
import NonlinearCorrectedClassical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
  ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual same-branch corrected positive powers have exponentially small boundary source W22, with all H2 and range hypotheses internally supplied. -/
theorem actual_corrected_exterior_oriented_graph_power_W22 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (e:E ≃ₗᵢ[ℝ] E) (origin:E)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r L : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hη : 0 < η)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r) (hL:0 ≤ L)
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
      HasActualW22Bound (fun y=>(max (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg
        ((fun x=>d.sumV x+closedDatumExtension z.2 x)∘Rigid.chart e origin) y) 0)^d.p) HP (C*Real.exp (-L*d.p)) ∧
      HasActualW22Bound (fun y=>(max (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg
        ((fun x=>d.sumU x+closedDatumExtension z.1 x)∘Rigid.chart e origin) y) 0)^(d.κ*d.p)) HP (C*Real.exp (-L*d.p)) := by
  obtain ⟨PE,B,hPE,hB,hExt⟩ := actual_corrected_exterior_value_source_bound
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hK hinside hσ hσ2 hη hχb hM hCc hr
  obtain ⟨PH,DH,hPH,hDH0,hH2⟩ := actual_corrected_exterior_oriented_graph_H2
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hK hinside hσ hσ2 hη hχb hχ.continuous hM hCc hr e origin
    hτ hcτ hηg hcηg hηb hcηb hζ hcζ hD hDS hDH hsupp hone hζone hdom
  obtain ⟨PP,A,hPP,hA,hpower⟩ := graph_cutoff_power_W22_uniform (hΩ.preimage (Rigid.chart e origin).continuous) hτ
    (hηg.of_le (by norm_cast)) hcηg hdom hB.le hDH0.le hk₀ hL
  refine ⟨PE+PH+PP,A,by positivity,hA,?_⟩
  intro d hp hfar z c a F hs hz hc
  have hpE:PE ≤ d.p:=by linarith
  have hpH:PH ≤ d.p:=by linarith
  have hpP:PP ≤ d.p:=by linarith
  have ha:0 ≤ a:=(Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hp0:0 < d.p:=by linarith [d.hp]
  have hzsum:‖z.1‖+‖z.2‖ ≤ max (2*M) Cc*a:=by
    have h1:‖z.1‖ ≤ M*a:=(norm_fst_le z).trans hz
    have h2:‖z.2‖ ≤ M*a:=(norm_snd_le z).trans hz
    have hh:=mul_le_mul_of_nonneg_right (le_max_left (2*M) Cc) ha
    linarith
  have hcs:(∑j,|c j|) ≤ max (2*M) Cc*a/d.p := hc.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right (2*M) Cc) ha) hp0.le)
  let correction:=closedSolutionCorrection d hχ.continuous z c hs hzsum hcs
  obtain ⟨hU,hV,_⟩:=actual_nonlinear_correction_classical hχ hnear correction
  obtain ⟨huH,hvH⟩:=hH2 d hpH hfar z c hs hz hc
  have hval (y:E) (hy:y∈tsupport ηg∩HP) :
      |d.sumU (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.1 (Rigid.chart e origin (euclideanGraphLift τ y))|+
        |d.sumV (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.2 (Rigid.chart e origin (euclideanGraphLift τ y))| ≤ B/d.p := by
    have hyD:=hsupp hy
    have hyΩ:=hDS hyD
    have hyb:y∈tsupport ηb:=subset_closure (by
      show ηb y≠0
      rw [hone hyD]
      norm_num)
    have hyζ:euclideanGraphLift τ y∈tsupport ζ:=subset_closure (by
      show ζ (euclideanGraphLift τ y)≠0
      rw [hζone y hyb]
      norm_num)
    have hh:=hExt d hpE z c hz hc (Rigid.chart e origin (euclideanGraphLift τ y)) (subset_closure hyΩ) (hfar _ ⟨hyΩ,hyζ⟩)
    linarith only [hh,abs_nonneg ((max (d.sumV (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.2 (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^d.p+∑j,c j*d.testingWeight χ j (Rigid.chart e origin (euclideanGraphLift τ y))),
      abs_nonneg ((max (d.sumU (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.1 (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^(d.κ*d.p)+∑j,c j*d.testingWeight χ j (Rigid.chart e origin (euclideanGraphLift τ y)))]
  have hUr:ContDiffOn ℝ 2 ((fun x=>d.sumU x+closedDatumExtension z.1 x)∘Rigid.chart e origin)
      ((Rigid.chart e origin) ⁻¹'Ω):=
    hU.comp (Rigid.chart_contDiff e origin).contDiffOn (fun _ hx=>hx)
  have hVr:ContDiffOn ℝ 2 ((fun x=>d.sumV x+closedDatumExtension z.2 x)∘Rigid.chart e origin)
      ((Rigid.chart e origin) ⁻¹'Ω):=
    hV.comp (Rigid.chart_contDiff e origin).contDiffOn (fun _ hx=>hx)
  exact hpower d.p d.κ hpP d.hκ _ _ hUr hVr hval huH hvH

end RadialPower.NonlinearFixedPoint

