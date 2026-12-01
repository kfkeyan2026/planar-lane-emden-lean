import PaperDirichletHigherLpOperators
import LinearSecondDerivativeLpBound
import LinearDirichletH1Continuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open scoped NNReal
open Set Filter MeasureTheory
open scoped ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Fixed-domain higher Sobolev source stability for the actual solutions.
The constant is chosen before all source and solution data. -/
theorem closed_dirichlet_higher_Lp_stability {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : closure Ω →ᵇ ℝ, ∀ u v : E → ℝ,
      IsH01Poisson Ω (closedDatumExtension f) u →
      IsH01Poisson Ω (closedDatumExtension g) v →
      ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
      MemWkp 2 (ENNReal.ofReal p) (fun x => u x-v x) Ω ∧
      ∀ w : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) (fun x => u x-v x) Ω,
      ∀ wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness (ENNReal.ofReal p) (fun x => w.weakGrad x i) Ω,
        secondWeakLpSize w wd ≤ C*‖f-g‖ := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ p by linarith)⟩
  obtain ⟨G,_hGc,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  obtain ⟨S,D,H,hS,hD,hH⟩ := closed_dirichlet_higher_Lp_operators hΩ hb hgraph hp G hG
  let C := ‖S‖+(∑ i,‖D i‖)+(∑ i,(‖D i‖+∑ j,‖H i j‖))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro f g u v hu hv huc hvc
  have hdiff := closed_dirichlet_difference_poisson hΩ f g u v hu hv
  have hclosed : ∀ x : closure Ω, u x-v x=G (f-g) x :=
    (hG (f-g) _ _ (fun x hx => closedDatumExtension_apply (f-g) x (subset_closure hx))
      (huc.sub hvc)).mpr hdiff
  have he : (S (f-g) : E → ℝ) =ᵐ[volume.restrict Ω] (fun x => u x-v x) := by
    filter_upwards [hS (f-g),self_mem_ae_restrict hΩ.measurableSet] with x hs hx
    rw [hs,closedDatumExtension_apply (G (f-g)) x (subset_closure hx)]
    exact (hclosed ⟨x,subset_closure hx⟩).symm
  refine ⟨finite_C2_continuous_poisson_global_W2_all hΩ hb hgraph
    (closedDatumExtension (f-g)).continuous.continuousOn hdiff (huc.sub hvc) (by linarith),?_⟩
  intro w wd
  exact (secondWeakLpSize_le_derivative_operators hΩ S D H hD hH (f-g) he w wd).trans
    (mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) (norm_nonneg _))

end PlanarArxiv.Construction
