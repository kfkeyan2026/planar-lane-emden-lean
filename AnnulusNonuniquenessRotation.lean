import LeastEnergyAttainedIdentification
import PdeEnergyClassicalEnergy
import SignedGreenLogKernel
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PlanarPDE.AnnulusNonuniqueness
open LeastEnergy LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The literal orientation-preserving Euclidean rotation. -/
def planeRotation (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  (Complex.orthonormalBasisOneI.repr.symm.trans (rotation (Circle.exp θ))).trans
    Complex.orthonormalBasisOneI.repr

@[simp] theorem planeRotation_zero (x : Plane) : planeRotation 0 x=x := by
  simp [planeRotation]

@[simp] theorem planeRotation_add (θ φ : ℝ) (x : Plane) :
    planeRotation (θ+φ) x=planeRotation θ (planeRotation φ x) := by
  simp [planeRotation, Circle.exp_add]

@[simp] theorem planeRotation_neg_apply (θ : ℝ) (x : Plane) :
    planeRotation (-θ) (planeRotation θ x)=x := by
  rw [←planeRotation_add,neg_add_cancel,planeRotation_zero]

@[simp] theorem planeRotation_pi (x : Plane) : planeRotation Real.pi x= -x := by
  simp only [planeRotation, LinearIsometryEquiv.trans_apply, rotation_apply]
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  simp only [neg_one_mul, map_neg, LinearIsometryEquiv.apply_symm_apply]

theorem planeRotation_joint_continuous :
    Continuous (fun t : ℝ×Plane => planeRotation t.1 t.2) := by
  change Continuous (fun t : ℝ×Plane => Complex.orthonormalBasisOneI.repr
    ((Circle.exp t.1 : ℂ)*Complex.orthonormalBasisOneI.repr.symm t.2))
  fun_prop

variable {D : Domain} (e : Plane ≃ₗᵢ[ℝ] Plane)
    (he : ∀x,x∈D.region ↔ e x∈D.region)
include e he

theorem symmetry_inverse_mem (x : Plane) : x∈D.region ↔ e.symm x∈D.region := by
  simpa using (he (e.symm x)).symm

theorem symmetry_closure_maps : MapsTo e (closure D.region) (closure D.region) :=
  (show MapsTo e D.region D.region from fun x hx=>(he x).mp hx).closure e.continuous

theorem symmetry_frontier_maps : MapsTo e (frontier D.region) (frontier D.region) := by
  intro x hx
  refine ⟨symmetry_closure_maps e he hx.1,?_⟩
  change x∈closure D.region ∧ x∉interior D.region at hx
  rw [D.isOpen.interior_eq] at hx ⊢
  exact fun hy=>hx.2 ((he x).mpr hy)

theorem symmetry_image_domain : e '' D.region=D.region := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he x).mp hx
  · intro hy
    exact ⟨e.symm y,(symmetry_inverse_mem e he y).mp hy,e.apply_symm_apply y⟩

theorem symmetry_preserves_domain :
    MeasurePreserving e (volume.restrict D.region) (volume.restrict D.region) := by
  have hh := e.measurePreserving.restrict_image_emb e.toHomeomorph.measurableEmbedding D.region
  rwa [symmetry_image_domain e he] at hh

/-- Pullback preserves the original positive classical system at the same exponents. -/
def pullback {p q : ℝ} (S : Solution D p q) : Solution D p q where
  u := S.u ∘ e
  v := S.v ∘ e
  continuous_u := S.continuous_u.comp e.continuous.continuousOn (symmetry_closure_maps e he)
  continuous_v := S.continuous_v.comp e.continuous.continuousOn (symmetry_closure_maps e he)
  smooth_u := fun x hx=>(S.smooth_u (e x) ((he x).mp hx)).comp x
    e.toContinuousLinearEquiv.contDiff.contDiffAt
  smooth_v := fun x hx=>(S.smooth_v (e x) ((he x).mp hx)).comp x
    e.toContinuousLinearEquiv.contDiff.contDiffAt
  positive_u := fun x hx=>S.positive_u (e x) ((he x).mp hx)
  positive_v := fun x hx=>S.positive_v (e x) ((he x).mp hx)
  boundary_u := fun x hx=>S.boundary_u (e x) (symmetry_frontier_maps e he hx)
  boundary_v := fun x hx=>S.boundary_v (e x) (symmetry_frontier_maps e he hx)
  equation_u := fun x hx=>by rw [e.laplacian_comp]; exact S.equation_u (e x) ((he x).mp hx)
  equation_v := fun x hx=>by rw [e.laplacian_comp]; exact S.equation_v (e x) ((he x).mp hx)

@[simp] theorem pullback_u {p q : ℝ} (S : Solution D p q) (x : Plane) :
    (pullback e he S).u x=S.u (e x) := rfl
@[simp] theorem pullback_v {p q : ℝ} (S : Solution D p q) (x : Plane) :
    (pullback e he S).v x=S.v (e x) := rfl

theorem pullback_power_integral {p q : ℝ} (S : Solution D p q) (b : ℝ) :
    (∫x in D.region,((pullback e he S).v x)^b)=∫x in D.region,(S.v x)^b :=
  (symmetry_preserves_domain e he).integral_comp e.toHomeomorph.measurableEmbedding (fun x=>(S.v x)^b)

/-- Actual cross-gradient energy is invariant under the same domain symmetry. -/
theorem pullback_energy (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 1<p) (hq : 1<q) (S : Solution D p q) :
    solutionEnergy (pullback e he S)=solutionEnergy S := by
  have h1 := EnergyGrowth.classical_solution_energy_identity D hg hp hq (pullback e he S)
  have h2 := EnergyGrowth.classical_solution_energy_identity D hg hp hq S
  exact h1.2.2.2.1.trans ((pullback_power_integral e he S (p+1)).trans h2.2.2.2.1.symm)

/-- The inverse rotation compares with every original positive solution,
so least energy is preserved without assuming a variational invariance principle. -/
theorem pullback_least_energy (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 1<p) (hq : 1<q) (S : Solution D p q) (hS : IsLeastEnergy S) :
    IsLeastEnergy (pullback e he S) := by
  intro V
  rw [pullback_energy e he hg hp hq S]
  exact (hS (pullback e.symm (symmetry_inverse_mem e he) V)).trans_eq
    (pullback_energy e.symm (symmetry_inverse_mem e he) hg hp hq V)

end PlanarPDE.AnnulusNonuniqueness
