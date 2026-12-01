import PaperGroundStateExpandingDirection
import PaperGroundStateEnergyCompact
import PaperGroundStateEnergyFaithful
import PaperHessianGalerkin

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak ProjectedSchur
variable (D:Domain) {p q:ℝ} (Z:Solution D p q) (hp:2≤p) (hq:2≤q)
local notation "μ" => volume.restrict D.region

def weightV:Energy D.isOpen→L[ℝ]Energy D.isOpen:=
  (factorV D Z hp).adjoint.comp (factorV D Z hp)
def weightU:Energy D.isOpen→L[ℝ]Energy D.isOpen:=
  (factorU D Z hq).adjoint.comp (factorU D Z hq)

theorem weights_selfAdjoint:IsSelfAdjoint (weightV D Z hp) ∧IsSelfAdjoint (weightU D Z hq):=by
  constructor <;> change ContinuousLinearMap.adjoint _=_ <;>
    simp only[weightV,weightU,adjoint_comp,adjoint_adjoint]

theorem weights_nonnegative:
    (∀g,0≤ inner ℝ (weightV D Z hp g) g) ∧(∀g,0≤ inner ℝ (weightU D Z hq g) g):=by
  constructor
  · intro g
    change 0≤ inner ℝ ((factorV D Z hp).adjoint (factorV D Z hp g)) g
    rw[adjoint_inner_left]
    exact real_inner_self_nonneg
  · intro g
    change 0≤ inner ℝ ((factorU D Z hq).adjoint (factorU D Z hq g)) g
    rw[adjoint_inner_left]
    exact real_inner_self_nonneg

theorem weights_compact (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x):
    IsCompactOperator (weightV D Z hp) ∧IsCompactOperator (weightU D Z hq):=by
  have hj:=valueMap_compact D hg
  constructor
  · exact (hj.clm_comp (rootV D Z hp)).clm_comp (factorV D Z hp).adjoint
  · exact (hj.clm_comp (rootU D Z hq)).clm_comp (factorU D Z hq).adjoint

theorem weightV_poisson (g:Energy D.isOpen):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    IsH01Poisson D.region (fun x=>p*(Z.v x)^(p-1)*j g x) (j (weightV D Z hp g)):=by
  apply Construction.poisson_source_congr_ae (square_weight_poisson D
    (fun x=>rootPower p (Z.v x)) (rootPower_memLp D Z.continuous_v (by linarith :1≤p) ∞) g)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw[rootPower_sq (by linarith :0≤p) (Z.positive_v x hx)]

theorem weightU_poisson (g:Energy D.isOpen):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    IsH01Poisson D.region (fun x=>q*(Z.u x)^(q-1)*j g x) (j (weightU D Z hq g)):=by
  apply Construction.poisson_source_congr_ae (square_weight_poisson D
    (fun x=>rootPower q (Z.u x)) (rootPower_memLp D Z.continuous_u (by linarith :1≤q) ∞) g)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw[rootPower_sq (by linarith :0≤q) (Z.positive_u x hx)]

/-- The abstract physical Hessian is exactly the original integral form
on arbitrary H01 energy directions and arbitrary weak-gradient witnesses. -/
theorem physical_hessian_integral (g k:Energy D.isOpen)
    (wg:MemW1pWitness 2 (valueMap (by norm_num) D.isOpen
      (D.compact.isBounded.subset subset_closure) g) D.region)
    (wk:MemW1pWitness 2 (valueMap (by norm_num) D.isOpen
      (D.compact.isBounded.subset subset_closure) k) D.region):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    physicalHessian (weightV D Z hp) (weightU D Z hq) (g,k)=
      2*(∫x in D.region,inner ℝ (wg.weakGrad x) (wk.weakGrad x))-
      q*(∫x in D.region,(Z.u x)^(q-1)*(j g x)^2)-
      p*(∫x in D.region,(Z.v x)^(p-1)*(j k x)^2):=by
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  have hi:=energy_inner_eq D.isOpen wg wk g k
    (valueMap_gradient D.isOpen (D.compact.isBounded.subset subset_closure) g wg).symm
    (valueMap_gradient D.isOpen (D.compact.isBounded.subset subset_closure) k wk).symm
  change 2*inner ℝ g k-inner ℝ ((factorU D Z hq).adjoint (factorU D Z hq g)) g-
    inner ℝ ((factorV D Z hp).adjoint (factorV D Z hp k)) k=_
  rw[hi,adjoint_inner_left,adjoint_inner_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  change _-‖mulL2 μ (fun x=>rootPower q (Z.u x)) _ (j g)‖^2-
    ‖mulL2 μ (fun x=>rootPower p (Z.v x)) _ (j k)‖^2=_
  have hu:∀ᵐx∂μ,0<Z.u x:=(ae_restrict_mem D.isOpen.measurableSet).mono (fun x hx=>Z.positive_u x hx)
  have hv:∀ᵐx∂μ,0<Z.v x:=(ae_restrict_mem D.isOpen.measurableSet).mono (fun x hx=>Z.positive_v x hx)
  rw[rootPower_multiplier_norm μ q (by linarith) hu,rootPower_multiplier_norm μ p (by linarith) hv]

end PlanarArxiv.GroundStateEnergy
