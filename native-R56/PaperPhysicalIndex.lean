import PaperPhysicalOperatorBridge
import PaperSymmetricIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 16000000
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

/-- For every complete Dirichlet-orthonormal basis, the actual integral
Hessian has eventually n plus the scalar negative index. -/
theorem physical_relative_index
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x)
    (hnondeg : ∀ f g : E ho,
      ((∀ h : E ho, inner ℝ f h=∫ x in Ω, a x*j ho hb g x*j ho hb h x) ∧
       (∀ h : E ho, inner ℝ g h=∫ x in Ω, b x*j ho hb f x*j ho hb h x)) →
      f=0 ∧ g=0)
    (basis : HilbertBasis ℕ ℝ (E ho)) :
    ∃ d : ℕ,
      IsGreatest (PaperRelativeIndex.negativeDimensions (fun x : E ho =>
        inner ℝ (physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ x) x)) d ∧
      ∀ᶠ n in atTop,
        IsGreatest (PaperRelativeIndex.negativeDimensions
          (fun z : PublicHilbertExhaustion.U basis n × PublicHilbertExhaustion.U basis n =>
            2*inner ℝ (z.1 : E ho) (z.2 : E ho)-
            (∫ x in Ω, b x*j ho hb z.1 x*j ho hb z.1 x)-
            (∫ x in Ω, a x*j ho hb z.2 x*j ho hb z.2 x))) (n+d) := by
  let : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  have has : (Ta).IsSymmetric := weightedPoisson_symmetric ho hb a ha hA
  have hbs : (Tb).IsSymmetric := weightedPoisson_symmetric ho hb b hb_cont hB
  have hac : IsCompactOperator Ta := isCompactOperator_weightedPoisson ho hb a ha hA
  have hbc : IsCompactOperator Tb := isCompactOperator_weightedPoisson ho hb b hb_cont hB
  have haP : ∀ x : E ho, 0 ≤ inner ℝ (Ta x) x := weightedPoisson_nonneg ho hb a ha hA haΩ
  have hbP : ∀ x : E ho, 0 ≤ inner ℝ (Tb x) x := weightedPoisson_nonneg ho hb b hb_cont hB hbΩ
  have hker : ∀ x : E ho, schur Cavg Ddiff x=0 → x=0 :=
    physical_schur_kernel_trivial ho hb a b ha hb_cont hA hB haΩ hbΩ hnondeg
  obtain ⟨d,hd,hevent⟩ := @symmetric_basis_index (E ho)
    inferInstance inferInstance (DirichletGradient.planarComplete ho hb) basis Ta Tb
    hac hbc has hbs haP hbP hker
  refine ⟨d,?_,?_⟩
  · rwa [physicalReducedOperator_eq_schur ho hb a b ha hb_cont hA hB haΩ hbΩ]
  · filter_upwards [hevent] with n hn
    simpa only [PublicHilbertExhaustion.finrank_U,
      physicalHessian_integral ho hb a b ha hb_cont hA hB] using hn

end PlanarArxiv.PhysicalSchur
