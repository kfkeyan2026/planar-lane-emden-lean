import PaperPhysicalOperatorBridge
import PaperSchurFiniteIndex
import PaperSymmetricIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open PDELib.FunctionSpaces.Sobolev
open PDELib.External.OpenAI.Analysis.PDE.Weak
open PlanarArxiv.ProjectedSchur
namespace PlanarArxiv.PhysicalSchur

variable {Ω : Set Plane}
variable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
variable (a b : Plane → ℝ) (ha : Continuous a) (hb_cont : Continuous b)
variable {M N : ℝ} (hA : ∀ x, |a x| ≤ M) (hB : ∀ x, |b x| ≤ N)
local notation "Ta" => weightedPoisson ho hb a ha hA
local notation "Tb" => weightedPoisson ho hb b hb_cont hB
local notation "Cavg" => (1/2:ℝ) • (Ta+Tb)
local notation "Ddiff" => (1/2:ℝ) • (Tb-Ta)

include ha hA in
theorem weighted_product_integrable (f g : E ho) :
    IntegrableOn (fun x => a x*j ho hb f x*j ho hb g x) Ω := by
  have hi := (Lp.memLp (cutoffL2 a ha hA (j ho hb f))).integrable_mul (Lp.memLp (j ho hb g))
  apply hi.congr
  filter_upwards [cutoffL2_ae a ha hA (j ho hb f)] with x hx
  change (cutoffL2 a ha hA (j ho hb f)) x*j ho hb g x=a x*j ho hb f x*j ho hb g x
  rw [hx]
  rfl

theorem average_weight_pair (f g : E ho) :
    inner ℝ (Cavg f) g=∫ x in Ω, ((a x+b x)/2)*j ho hb f x*j ho hb g x := by
  have hiA := weighted_product_integrable ho hb a ha hA f g
  have hiB := weighted_product_integrable ho hb b hb_cont hB f g
  change inner ℝ ((1/2:ℝ) • (Ta f+Tb f)) g=_
  rw [real_inner_smul_left,inner_add_left,
    weightedPoisson_weak_test ho hb a ha hA,
    weightedPoisson_weak_test ho hb b hb_cont hB,
    ←integral_add hiA hiB,←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

theorem difference_weight_pair (f g : E ho) :
    inner ℝ (Ddiff f) g=∫ x in Ω, ((b x-a x)/2)*j ho hb f x*j ho hb g x := by
  have hiA := weighted_product_integrable ho hb a ha hA f g
  have hiB := weighted_product_integrable ho hb b hb_cont hB f g
  change inner ℝ ((1/2:ℝ) • (Tb f-Ta f)) g=_
  rw [real_inner_smul_left,inner_sub_left,
    weightedPoisson_weak_test ho hb b hb_cont hB,
    weightedPoisson_weak_test ho hb a ha hA,
    ←integral_sub hiB hiA,←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

def physicalReconstruction
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) (s : E ho) : E ho :=
    (physicalPositiveBlock ho hb a b ha hb_cont hA hB haΩ hbΩ).symm (Ddiff s)

theorem physical_scalar_integral
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) (s : E ho) :
    inner ℝ (physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ s) s=
      inner ℝ s s-(∫ x in Ω, ((a x+b x)/2)*j ho hb s x*j ho hb s x)+
      (∫ x in Ω, ((b x-a x)/2)*j ho hb s x*
        j ho hb (physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s) x) := by
  let z := physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s
  have hs : ∀ f g : E ho, inner ℝ (Ddiff f) g=inner ℝ f (Ddiff g) := by
    intro f g
    change inner ℝ ((1/2:ℝ) • (Tb f-Ta f)) g=inner ℝ f ((1/2:ℝ) • (Tb g-Ta g))
    simp only [inner_smul_left,inner_smul_right,RCLike.conj_to_real,inner_sub_left,inner_sub_right,
      weightedPoisson_symmetric ho hb b hb_cont hB,
      weightedPoisson_symmetric ho hb a ha hA]
  change inner ℝ (s-Cavg s+Ddiff z) s=_
  rw [inner_add_left,inner_sub_left,average_weight_pair,hs z s,
    show inner ℝ z (Ddiff s)=inner ℝ (Ddiff s) z from real_inner_comm (Ddiff s) z,
    difference_weight_pair]

theorem physical_scalar_finite_index
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) :
    ∃ d : ℕ, IsGreatest (PaperRelativeIndex.negativeDimensions (fun s : E ho =>
      inner ℝ (physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ s) s)) d := by
  have hca : IsCompactOperator Cavg :=
    ((isCompactOperator_weightedPoisson ho hb a ha hA).add
      (isCompactOperator_weightedPoisson ho hb b hb_cont hB)).smul (1/2:ℝ)
  have hcd : IsCompactOperator Ddiff :=
    ((isCompactOperator_weightedPoisson ho hb b hb_cont hB).sub
      (isCompactOperator_weightedPoisson ho hb a ha hA)).smul (1/2:ℝ)
  rw [physicalReducedOperator_eq_schur ho hb a b ha hb_cont hA hB haΩ hbΩ]
  exact (schur_finite_negative_index Cavg Ddiff hca hcd).2

theorem physical_reconstruction_weak
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) (s h : E ho) :
    let z := physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s
    inner ℝ z h+(∫ x in Ω, ((a x+b x)/2)*j ho hb z x*j ho hb h x)=
      ∫ x in Ω, ((b x-a x)/2)*j ho hb s x*j ho hb h x := by
  let e := physicalPositiveBlock ho hb a b ha hb_cont hA hB haΩ hbΩ
  have he := e.apply_symm_apply (Ddiff s)
  have he' : physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s+
      Cavg (physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s)=Ddiff s := by
    simpa only [e,physicalPositiveBlock_apply,physicalReconstruction] using he
  have hh := congrArg (fun z : E ho => inner ℝ z h) he'
  simpa only [inner_add_left,average_weight_pair,difference_weight_pair] using hh

theorem physical_reconstruction_unique
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) (s y : E ho)
    (hy : ∀ h : E ho, inner ℝ y h+
      (∫ x in Ω, ((a x+b x)/2)*j ho hb y x*j ho hb h x)=
        ∫ x in Ω, ((b x-a x)/2)*j ho hb s x*j ho hb h x) :
    y=physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s := by
  let e := physicalPositiveBlock ho hb a b ha hb_cont hA hB haΩ hbΩ
  have hpair (h : E ho) : inner ℝ (e y) h=inner ℝ (Ddiff s) h := by
    rw [show e y=y+Cavg y from physicalPositiveBlock_apply ho hb a b ha hb_cont hA hB haΩ hbΩ y,
      inner_add_left,average_weight_pair,difference_weight_pair]
    exact hy h
  have hzero : inner ℝ (e y-Ddiff s) (e y-Ddiff s)=0 := by
    rw [inner_sub_left,hpair,sub_self]
  have he : e y=Ddiff s := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  apply e.injective
  exact he.trans (e.apply_symm_apply (Ddiff s)).symm

/-- The physical integral square completion, with the same reconstructed
z that solves (-Δ+c)z=ds in Dirichlet energy coordinates. -/
theorem physical_square_completion
    (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x) (s t : E ho) :
    let z := physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s
    physicalHessian Ta Tb (normalizedRotation (s,t))=
      inner ℝ (physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ s) s-
      (inner ℝ (t+z) (t+z)+
        (∫ x in Ω, ((a x+b x)/2)*j ho hb (t+z) x*j ho hb (t+z) x)) := by
  let : CompleteSpace (E ho) := DirichletGradient.planarComplete ho hb
  have has : (Ta).IsSymmetric := weightedPoisson_symmetric ho hb a ha hA
  have hbs : (Tb).IsSymmetric := weightedPoisson_symmetric ho hb b hb_cont hB
  have hcs : (Cavg).IsSymmetric := by
    intro f g
    change inner ℝ ((1/2:ℝ) • (Ta f+Tb f)) g=inner ℝ f ((1/2:ℝ) • (Ta g+Tb g))
    simp only [inner_smul_left,inner_smul_right,RCLike.conj_to_real,inner_add_left,inner_add_right,
      weightedPoisson_symmetric ho hb a ha hA,weightedPoisson_symmetric ho hb b hb_cont hB]
  have hds : (Ddiff).IsSymmetric := by
    intro f g
    change inner ℝ ((1/2:ℝ) • (Tb f-Ta f)) g=inner ℝ f ((1/2:ℝ) • (Tb g-Ta g))
    simp only [inner_smul_left,inner_smul_right,RCLike.conj_to_real,inner_sub_left,inner_sub_right,
      weightedPoisson_symmetric ho hb b hb_cont hB,weightedPoisson_symmetric ho hb a ha hA]
  have hc := average_nonneg Ta Tb
    (weightedPoisson_nonneg ho hb a ha hA haΩ)
    (weightedPoisson_nonneg ho hb b hb_cont hB hbΩ)
  have he : physicalPositiveBlock ho hb a b ha hb_cont hA hB haΩ hbΩ=positiveEquiv Cavg hc := by
    ext x
    rw [physicalPositiveBlock_apply,positiveEquiv_apply]
  have hinv : Ring.inverse (1+Cavg)=
      (physicalPositiveBlock ho hb a b ha hb_cont hA hB haΩ hbΩ).symm.toContinuousLinearMap := by
    rw [he,positive_inverse_eq]
  have hrot : physicalHessian Ta Tb (normalizedRotation (s,t))=rotatedHessian Cavg Ddiff s t := by
    set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      exact @symmetric_hessian_rotation (E ho) inferInstance inferInstance
        (DirichletGradient.planarComplete ho hb) Ta Tb has hbs s t
  have hsq : rotatedHessian Cavg Ddiff s t=inner ℝ (schur Cavg Ddiff s) s-
      inner ℝ ((1+Cavg) (t+Ring.inverse (1+Cavg) (Ddiff s)))
        (t+Ring.inverse (1+Cavg) (Ddiff s)) := by
    set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      exact @symmetric_square_completion (E ho) inferInstance inferInstance
        (DirichletGradient.planarComplete ho hb) Cavg Ddiff hcs hds hc s t
  refine (hrot.trans hsq).trans ?_
  apply congrArg₂ (fun x y : ℝ => x-y)
  · exact congrArg (fun L : E ho →L[ℝ] E ho => inner ℝ (L s) s)
      (physicalReducedOperator_eq_schur ho hb a b ha hb_cont hA hB haΩ hbΩ).symm
  · have hz : Ring.inverse (1+Cavg) (Ddiff s)=
        physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s :=
      congrArg (fun L : E ho →L[ℝ] E ho => L (Ddiff s)) hinv
    refine (congrArg (fun z : E ho => inner ℝ ((1+Cavg) (t+z)) (t+z)) hz).trans ?_
    change inner ℝ ((t+physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s)+
      Cavg (t+physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s))
      (t+physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s)=_
    rw [inner_add_left]
    exact congrArg (fun r : ℝ =>
      inner ℝ (t+physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s)
        (t+physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s)+r)
      (average_weight_pair ho hb a b ha hb_cont hA hB
        (t+physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s)
        (t+physicalReconstruction ho hb a b ha hb_cont hA hB haΩ hbΩ s))

end PlanarArxiv.PhysicalSchur
