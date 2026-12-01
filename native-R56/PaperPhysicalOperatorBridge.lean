import PaperPhysicalKernel
import PaperBasisIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open PDELib.FunctionSpaces.Sobolev
open PlanarArxiv.ProjectedSchur
open scoped Topology
namespace PlanarArxiv.PhysicalSchur

variable {Ω : Set Plane}
variable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
variable (a b : Plane → ℝ) (ha : Continuous a) (hb_cont : Continuous b)
variable {M N : ℝ} (hA : ∀ x, |a x| ≤ M) (hB : ∀ x, |b x| ≤ N)
local notation "Ta" => weightedPoisson ho hb a ha hA
local notation "Tb" => weightedPoisson ho hb b hb_cont hB
local notation "Cavg" => (1/2:ℝ) • (Ta+Tb)
local notation "Ddiff" => (1/2:ℝ) • (Tb-Ta)

theorem physicalHessian_integral (f g : E ho) :
    physicalHessian Ta Tb (f,g)=2*inner ℝ f g-
      (∫ x in Ω, b x*j ho hb f x*j ho hb f x)-
      (∫ x in Ω, a x*j ho hb g x*j ho hb g x) := by
  rw [physicalHessian,weightedPoisson_weak_test,weightedPoisson_weak_test]

theorem physicalReducedOperator_eq_schur
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) :
    physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ=schur Cavg Ddiff := by
  let : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  have hc := average_nonneg Ta Tb
    (weightedPoisson_nonneg ho hb a ha hA haΩ)
    (weightedPoisson_nonneg ho hb b hb_cont hB hbΩ)
  have he : physicalPositiveBlock ho hb a b ha hb_cont hA hB haΩ hbΩ=positiveEquiv Cavg hc := by
    ext x
    rw [physicalPositiveBlock_apply,positiveEquiv_apply]
  simp only [physicalReducedOperator,schur,he,positive_inverse_eq Cavg hc]
  ext x
  rfl

theorem physical_schur_kernel_trivial
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x)
    (hnondeg : ∀ f g : E ho,
      ((∀ h : E ho, inner ℝ f h=∫ x in Ω, a x*j ho hb g x*j ho hb h x) ∧
       (∀ h : E ho, inner ℝ g h=∫ x in Ω, b x*j ho hb f x*j ho hb h x)) →
      f=0 ∧ g=0) :
    ∀ x : E ho, schur Cavg Ddiff x=0 → x=0 := by
  intro x hx
  have hxe : x ∈ LinearMap.ker
      (physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ).toLinearMap := by
    change physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ x=0
    rwa [physicalReducedOperator_eq_schur ho hb a b ha hb_cont hA hB haΩ hbΩ]
  let e := physicalKernelEquiv ho hb a b ha hb_cont hA hB haΩ hbΩ
  let y := e.symm ⟨x,hxe⟩
  have hy := (mem_physicalWeakSystem_ker_iff ho hb a b ha hb_cont hA hB y.val.1 y.val.2).mp y.property
  have hz := hnondeg y.val.1 y.val.2 hy
  have hy0 : y=0 := Subtype.ext (Prod.ext hz.1 hz.2)
  have hxy : e y=⟨x,hxe⟩ := e.apply_symm_apply ⟨x,hxe⟩
  have hzero : e (0 : LinearMap.ker (physicalWeakSystem ho hb a b ha hb_cont hA hB).toLinearMap)=0 :=
    e.toLinearMap.toAddMonoidHom.map_zero
  have hxy' := hxy.symm.trans ((congrArg e hy0).trans hzero)
  exact congrArg Subtype.val hxy'


end PlanarArxiv.PhysicalSchur
