import LinearOddSobolevReflection
import ProjectionGraphTangentialH01
import ProjectionGraphH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

def oddH2DerivativeWitnesses {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP)
    (i : Fin 2) :
    DeGiorgi.MemW1pWitness 2 (fun x => (oddReflectionWitness hu w).weakGrad x i) univ := by
  by_cases hi : i = 0
  · subst i
    apply sobolevRepresentativeWitness (oddReflectionWitness ht (wd 0))
    exact Eventually.of_forall (fun x => (oddReflectionWitness_gradient_zero hu w x).symm)
  · have hi1 : i = 1 := by omega
    subst i
    apply sobolevRepresentativeWitness (evenReflectionWitness (by norm_num) (wd 1))
    simpa only [Measure.restrict_univ] using (oddReflectionWitness_gradient_one hu w).symm

theorem oddH2DerivativeWitnesses_zero_zero {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP) (x : E) :
    (oddH2DerivativeWitnesses hu w ht wd 0).weakGrad x 0 =
      oddExtension (fun y => (wd 0).weakGrad y 0) x := by
  change (oddReflectionWitness ht (wd 0)).weakGrad x 0 = _
  exact oddReflectionWitness_gradient_zero ht (wd 0) x

theorem oddH2DerivativeWitnesses_one_one {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP) (x : E) :
    (oddH2DerivativeWitnesses hu w ht wd 1).weakGrad x 1 =
      oddExtension (fun y => (wd 1).weakGrad y 1) x := rfl

theorem oddH2DerivativeWitnesses_zero_one {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP) :
    (fun x => (oddH2DerivativeWitnesses hu w ht wd 0).weakGrad x 1) =ᵐ[volume]
      evenExtension (fun y => (wd 0).weakGrad y 1) :=
  oddReflectionWitness_gradient_one ht (wd 0)

theorem oddH2DerivativeWitnesses_one_zero {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP) (x : E) :
    (oddH2DerivativeWitnesses hu w ht wd 1).weakGrad x 0 =
      evenExtension (fun y => (wd 1).weakGrad y 0) x := rfl

theorem oddExtension_neg_add (f g : E → ℝ) (x : E) :
    -(oddExtension f x+oddExtension g x) = oddExtension (fun y => -(f y+g y)) x := by
  unfold oddExtension
  split_ifs <;> ring

theorem oddH2_negative_trace {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP) (x : E) :
    -((oddH2DerivativeWitnesses hu w ht wd 0).weakGrad x 0+
      (oddH2DerivativeWitnesses hu w ht wd 1).weakGrad x 1) =
      oddExtension (fun y => -((wd 0).weakGrad y 0+(wd 1).weakGrad y 1)) x := by
  rw [oddH2DerivativeWitnesses_zero_zero, oddH2DerivativeWitnesses_one_one]
  exact oddExtension_neg_add _ _ x

theorem oddExtension_hasCompactSupport {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (oddExtension u) := by
  have he : HasCompactSupport ((HP).indicator u) := by
    apply hu.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have hx0 : u x = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hx (by simp only [indicator_apply, hx0, ite_self])
  rw [oddExtension_eq_zeroExtension_difference]
  exact he.sub (he.comp_homeomorph normalReflection.toHomeomorph)

/-- For the actual graph Poisson solution, the tangential zero trace
needed by odd H2 reflection is proved by the equation itself. Neither it
nor second derivative regularity is an added hypothesis. -/
theorem compact_graph_poisson_odd_H2 {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u HP)
    (w : DeGiorgi.MemW1pWitness 2 u HP) {g : E → ℝ}
    (hg : MemLp g 2 (volume.restrict HP))
    (heq : ∀ φ, DeGiorgi.MemH01 φ HP → ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
      (∫ x in HP, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in HP, g x*φ x) :
    ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => (oddReflectionWitness hu w).weakGrad x i) univ := by
  have ht := compact_graph_poisson_tangential_memH01 hχ hc hu w hg heq
  have hd := compact_graph_poisson_H2 hχ hc hu w hg heq
  exact fun i => (oddH2DerivativeWitnesses hu w ht (fun j => (hd j).someWitness) i).memW1p

end RadialPower.ProjectedLinear
