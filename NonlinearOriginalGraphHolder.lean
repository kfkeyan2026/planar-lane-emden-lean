import NonlinearGraphSourceH4
import NonlinearH4ClassicalSize
import NonlinearClassicalRepresentative
import NonlinearGraphClassicalCutoff
import ProjectionRigidClassicalEstimate
import ProjectionClassicalHalfBall
import NonlinearGraphClassicalHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The genuine original all-H01 Poisson equation supplies every localized graph variational equation required by the quantitative same-function boundary estimate. -/
theorem original_poisson_graph_classical_halfBall_uniform
    {τ:ℝ → ℝ} (hτ:ContDiff ℝ 4 τ) (hcτ:HasCompactSupport τ)
    {η:Fin 3 → E → ℝ} (hη:∀i,ContDiff ℝ (⊤:ℕ∞) (η i)) (hcη:∀i,HasCompactSupport (η i))
    {q r:ℝ}{c:E} (hq:2<q) (hc:0 ≤ c 1) (hr:0<r)
    (hηone:EqOn (η 2) (fun _=>1) (ball c r∩HP)) :
    ∃C:ℝ,0<C ∧ ∀(Ω:Set E)(_hΩ:IsOpen Ω)(_hb:Bornology.IsBounded Ω)(D:Fin 3 → Set E)
      (_hD:∀i,IsOpen (D i)) (_hDS:∀i,D i⊆euclideanGraphLift τ ⁻¹'Ω)
      (_hDH:∀i,D i⊆HP) (f P v R:E → ℝ)(A:ℝ)
      (_hs:∀i,tsupport (η i)∩HP⊆D i)
      (_h01:EqOn (η 0) (fun _=>1) (D 1))
      (_h12:EqOn (η 1) (fun _=>1) (D 2))
      (wb:DeGiorgi.MemW1pWitness 2 v HP),
      Continuous f → Continuous P → ProjectionWeak.IsH01Poisson Ω f P → HasActualW22Bound R HP A → EqOn v (P∘euclideanGraphLift τ) (D 0) → 
      (∀i,∀x∈tsupport (η i)∩HP,f (euclideanGraphLift τ x)=R x) → 
      (∀i,∀x∈tsupport (η i),x∈euclideanGraphLift τ ⁻¹'Ω↔x∈HP) → 
      ClassicalHalfBallC2Bound q c r (P∘euclideanGraphLift τ) (C*(A+w12Size wb)) := by
  obtain ⟨C,hC,hbound⟩:=graph_replacement_classical_halfBall_uniform hτ hcτ
    (fun i=>(hη i).of_le (by norm_cast)) hcη hq hc hr hηone
  refine ⟨C,hC,?_⟩
  intro Ω hΩ hb D hD hDS hDH f P v R A hs h01 h12 wb hf hP hPoisson hRW he hRep hdom
  have hHP:IsOpen HP:=isOpen_lt continuous_const (by fun_prop)
  have hLP(i:Fin 3):LocalizedGraphPoisson Ω HP τ (η i) f P:=
    compact_C2_localized_graph_poisson hΩ hb hHP (hτ.of_le (by norm_num)) hcτ
      (hη i) (hcη i) (hdom i) hf hPoisson
  exact hbound Ω D hD hDS hDH f P v R A hs h01 h12 wb hP hRW he hRep hLP

end RadialPower.Residual.Spatial
