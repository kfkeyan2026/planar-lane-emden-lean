import GreenQuotientOperator
import LinearBarrierPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal BoundedContinuousFunction
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear RadialPower.SignedGreen
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Reciprocity is a consequence of the two genuine all-H01 equations. -/
theorem weak_poisson_reciprocity {Ω : Set E} {f g u v : E → ℝ}
    (hu : IsH01Poisson Ω f u) (hv : IsH01Poisson Ω g v) :
    (∫x in Ω,f x*v x) = ∫x in Ω,g x*u x := by
  let wu := DeGiorgi.MemW1p.someWitness hu.1.1
  let wv := DeGiorgi.MemW1p.someWitness hv.1.1
  rw [← (hu.2 wu v hv.1 wv).2,← (hv.2 wv u hu.1 wu).2]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => real_inner_comm _ _)

/-- Nonnegative compact smooth test pairings are forced by the true weak
 Dirichlet equation. The adjoint test solution is constructed internally. -/
theorem weak_poisson_nonnegative_smooth_pairing {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : ∀ᵐx∂volume.restrict Ω,0≤f x)
    (hP : IsH01Poisson Ω f u) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφn : ∀x,0≤φ x) :
    0≤∫x in Ω,φ x*u x := by
  have hφmem : MemLp φ ∞ (volume.restrict Ω) :=
    hφ.continuous.memLp_top_of_hasCompactSupport hφc _
  have hbase := (boundedDirichletRep_spec hΩ hb hg φ hφmem).2.1
  obtain ⟨v,hv,ha,hvz,hvlap⟩ := finite_C4_classical_Dirichlet_solution
    hΩ hb hg (hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) hbase
  have hPv : IsH01Poisson Ω φ v := hbase.congr_ae ha.symm
  have hvn := RadialPower.Residual.classical_zero_dirichlet_nonneg hΩ hb hv hvz
    (fun x hx => by rw [hvlap x hx]; exact hφn x)
  have hi : 0≤∫x in Ω,f x*v x := by
    apply integral_nonneg_of_ae
    filter_upwards [hf,ae_restrict_mem hΩ.measurableSet] with x hfx hx
    exact mul_nonneg hfx (hvn x (subset_closure hx))
  rwa [weak_poisson_reciprocity hP hPv] at hi

end PlanarPDE.GreenQuotient




