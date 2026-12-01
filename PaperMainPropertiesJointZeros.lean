import MainPropertiesJointZeros
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperMainPropertiesJointFamily
import PaperUniqueReducedZeroFamilyAPI

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen LinearInverse ProjectionCell Geometric NonlinearFixedPoint
  ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Both genuine normalizations have exactly the same zeros because their
positive scalar coefficients multiply the same literal physical force. -/
theorem main_properties_joint_zero_iff {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr Cold C B b p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cold p χ K)
    (Bf:ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K)
    (hu:A.uf=Bf.uf) (hv:A.vf=Bf.vf) (hk₀:0<k₀) (hbpos:0<b)
    (κ:Icc k₀ k₁) (ξ:K) :
    A.normalizedForce (κ,ξ)=0 ↔ Bf.F κ ξ=0 := by
  rw [A.normalizedForce_eq_ambientForce]
  have hc:=canonical_outer_coefficients_pos (hk₀.trans_le κ.property.1)
  have hco: (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹≠0 :=
    inv_ne_zero (mul_ne_zero hc.1.ne' hc.2.ne')
  have hpne:p^2≠0:=pow_ne_zero 2 (zero_lt_one.trans (Bf.hp κ)).ne'
  constructor
  · intro hz
    apply funext
    intro i
    have hh:=congrFun hz i
    change (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
      (p^2 • nonlinearForce p ((κ:ℝ)*p) (A.uf κ ξ) (A.vf κ ξ) (ξ.val i) (3*ρ))=0 at hh
    have hr:=((smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hco)).resolve_left hpne)
    rw [hu,hv] at hr
    rw [Bf.normalized_eq κ]
    change (_ : ℝ) • (p^2 • nonlinearForce p ((κ:ℝ)*p) (Bf.uf κ ξ) (Bf.vf κ ξ) (ξ.val i) (3*ρ))=0
    rw [hr,smul_zero,smul_zero]
  · intro hz
    apply funext
    intro i
    have hh:=congrFun hz i
    rw [Bf.normalized_eq κ] at hh
    change (exactOuterAlpha p κ (Bf.Zm κ ξ i).1 (Bf.Zm κ ξ i).2 (Bf.hp κ) (Bf.hq κ)*
      exactOuterBeta p κ (Bf.Zm κ ξ i).1 (Bf.Zm κ ξ i).2 (Bf.hp κ) (Bf.hq κ))⁻¹ •
      (p^2 • nonlinearForce p ((κ:ℝ)*p) (Bf.uf κ ξ) (Bf.vf κ ξ) (ξ.val i) (3*ρ))=0 at hh
    have hw:=Bf.weights κ ξ ξ.property i
    have he:=inv_ne_zero (mul_ne_zero (hbpos.trans_le hw.1).ne' (hbpos.trans_le hw.2.1).ne')
    have hr:=((smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left he)).resolve_left hpne)
    change (_ : ℝ) • (p^2 • nonlinearForce p ((κ:ℝ)*p) (A.uf κ ξ) (A.vf κ ξ) (ξ.val i) (3*ρ))=0
    rw [hu,hv,hr,smul_zero,smul_zero]

end PlanarArxiv.Construction
