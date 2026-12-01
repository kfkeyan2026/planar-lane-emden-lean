import NonlinearExteriorSourceIdentity
import NonlinearOriginalGraphHolder
import NonlinearGraphClassicalCutoff
import ProjectionRigidPoisson
import ProjectionRigidBoundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Exact nonlinear cancellation and the genuine original variational equation
transport by a genuine rigid all-H01 pullback and transfer the source estimate to the SAME correction, including the
flat boundary. The common constant depends only on the fixed graph/cutoffs. -/
theorem actual_correction_oriented_graph_replacement_holder_uniform
    (e:E ≃ₗᵢ[ℝ] E) (origin:E)
    {τ:ℝ → ℝ} (hτ:ContDiff ℝ 4 τ) (hcτ:HasCompactSupport τ)
    {η:Fin 3 → E → ℝ} (hη:∀i,ContDiff ℝ (⊤:ℕ∞) (η i))
    (hcη:∀i,HasCompactSupport (η i))
    {q r:ℝ}{center:E} (hq:2<q) (hcenter:0 ≤ center 1) (hr:0<r)
    (hηone:EqOn (η 2) (fun _=>1) (ball center r∩HP)) :
    ∃C:ℝ,0<C ∧ ∀{N:ℕ}{Ω:Set E}
      (hΩ:IsOpen Ω)(hb:Bornology.IsBounded Ω)
      (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
      (k₀ k₁ ρ H Cg Cr m:ℝ)(K:Set (Fin N → E))
      (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
      (χ:ℝ → ℝ), Continuous χ →
      ∀(z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))(c:Fin N×Fin 2 → ℝ),
      (let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
       d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
         (closedDatumExtension z.1) (closedDatumExtension z.2) c) →
      ∀(D:Fin 3 → Set E), (∀i,IsOpen (D i)) →
      (∀i,D i⊆euclideanGraphLift τ ⁻¹'((Rigid.chart e origin) ⁻¹'Ω)) → (∀i,D i⊆HP) →
      (∀i,tsupport (η i)∩HP⊆D i) →
      EqOn (η 0) (fun _=>1) (D 1) → EqOn (η 1) (fun _=>1) (D 2) →
      (∀i,∀x∈tsupport (η i),x∈euclideanGraphLift τ ⁻¹'((Rigid.chart e origin) ⁻¹'Ω)↔x∈HP) →
      ∀(ηg:E → ℝ), EqOn ηg (fun _=>1) (D 0) →
      ∀(RU RV:E → ℝ)(A B:ℝ),
      HasActualW22Bound (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg ((closedDatumExtension z.1:E → ℝ)∘Rigid.chart e origin)) HP B →
      HasActualW22Bound (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg ((closedDatumExtension z.2:E → ℝ)∘Rigid.chart e origin)) HP B →
      HasActualW22Bound RU HP A → HasActualW22Bound RV HP A →
      (∀i,∀y∈tsupport (η i)∩HP,
        (max (d.sumV (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.2 (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^d.p-
          (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^d.p)+
          (∑j,c j*d.testingWeight χ j (Rigid.chart e origin (euclideanGraphLift τ y)))=RU y) →
      (∀i,∀y∈tsupport (η i)∩HP,
        (max (d.sumU (Rigid.chart e origin (euclideanGraphLift τ y))+closedDatumExtension z.1 (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^(d.κ*d.p)-
          (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (Rigid.chart e origin (euclideanGraphLift τ y))) 0)^(d.κ*d.p))+
          (∑j,c j*d.testingWeight χ j (Rigid.chart e origin (euclideanGraphLift τ y)))=RV y) →
      ClassicalHalfBallC2Bound q center r
        (((closedDatumExtension z.1:E → ℝ)∘Rigid.chart e origin)∘euclideanGraphLift τ) (C*(A+B)) ∧
      ClassicalHalfBallC2Bound q center r
        (((closedDatumExtension z.2:E → ℝ)∘Rigid.chart e origin)∘euclideanGraphLift τ) (C*(A+B)) := by
  obtain ⟨C,hC,hbound⟩:=original_poisson_graph_classical_halfBall_uniform
    hτ hcτ hη hcη hq hcenter hr hηone
  refine ⟨C,hC,?_⟩
  intro N Ω hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K d χ hχ z c hsol
    D hD hDS hDH hs h01 h12 hdom ηg honeg RU RV A B hu hv hRU hRV heU heV
  obtain ⟨hPU,hPV,hFU,hFV⟩:=actual_correction_exterior_source_poisson d hχ z c hsol
  have hgen (f:E → ℝ)(P:closure Ω →ᵇ ℝ)(R:E → ℝ)
      (hf:ContinuousOn f (closure Ω))
      (hP:IsH01Poisson Ω f (closedDatumExtension P))
      (hbase:HasActualW22Bound (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg ((closedDatumExtension P:E → ℝ)∘Rigid.chart e origin)) HP B)
      (hR:HasActualW22Bound R HP A)
      (he:∀i,∀y∈tsupport (η i)∩HP,f (Rigid.chart e origin (euclideanGraphLift τ y))=R y) :
      ClassicalHalfBallC2Bound q center r
        (((closedDatumExtension P:E → ℝ)∘Rigid.chart e origin)∘euclideanGraphLift τ) (C*(A+B)) := by
    let ff:=closedDatumExtension (closedContinuousDatum hb f hf)
    have heff:EqOn f ff Ω:=by
      intro x hx
      rw [show ff x=closedContinuousDatum hb f hf ⟨x,subset_closure hx⟩ from
        closedDatumExtension_apply _ x (subset_closure hx)]
      rfl
    have hPff:=isH01Poisson_source_congr hΩ hP heff
    obtain ⟨wb,wbd,hwb⟩:=hbase
    have hb0:w12Size wb ≤ B:=(w22Size_first_le wb wbd).trans hwb
    have hbaseEq:EqOn (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg ((closedDatumExtension P:E → ℝ)∘Rigid.chart e origin))
        (((closedDatumExtension P:E → ℝ)∘Rigid.chart e origin)∘euclideanGraphLift τ) (D 0):=by
      intro x hx
      simp only [graphCutoffProfile,indicator_of_mem (hDS 0 hx),honeg hx,one_mul]
    have hrep:∀i,∀y∈tsupport (η i)∩HP,ff (Rigid.chart e origin (euclideanGraphLift τ y))=R y:=by
      intro i y hy
      rw [←heff (hDS i (hs i hy))]
      exact he i y hy
    have hPr:=Rigid.isH01Poisson_comp_chart e origin hΩ hPff
    exact (hbound ((Rigid.chart e origin) ⁻¹'Ω)
      (hΩ.preimage (Rigid.chart e origin).continuous)
      (Rigid.chart_preimage_bounded e origin hb) D hD hDS hDH
      (ff∘Rigid.chart e origin) ((closedDatumExtension P:E → ℝ)∘Rigid.chart e origin)
      (graphCutoffProfile ((Rigid.chart e origin) ⁻¹'Ω) τ ηg ((closedDatumExtension P:E → ℝ)∘Rigid.chart e origin)) R A hs h01 h12 wb
      (ff.continuous.comp (Rigid.chart e origin).continuous)
      ((closedDatumExtension P).continuous.comp (Rigid.chart e origin).continuous)
      hPr hR hbaseEq hrep hdom).mono
        (mul_le_mul_of_nonneg_left (by linarith only [hb0]) hC.le)
  exact ⟨hgen _ z.1 RU hFU hPU hu hRU heU,hgen _ z.2 RV hFV hPV hv hRV heV⟩

end RadialPower.NonlinearFixedPoint

