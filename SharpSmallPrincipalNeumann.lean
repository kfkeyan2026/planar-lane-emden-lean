import SharpHessianScalarEvaluation
import SharpHalfDiskSupportedMultiplier
import SharpNeumannInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter Metric
open scoped NNReal Topology ContDiff
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

def fixedDiskScalarHessian {α : ℝ≥0} (hα : 0<α) (hα1 : α<1) (v w : ℂ) :
    FlatHolderData α 1 →L[ℝ]
      BoundedHolderSpace (X:=flatHalfDisk 2) (F:=ℝ) α :=
  oddDiskScalarHessianCLM hα hα1 (by norm_num : (0:ℝ)<3)
    (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3) v w

def fixedDiskPrincipalOperator {α : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (a b : FlatHolderData α 1) : FlatHolderData α 1 →L[ℝ] FlatHolderData α 1 :=
  (halfDiskSupportedMultiplier a).comp (fixedDiskScalarHessian hα hα1 Complex.I 1)+
    (halfDiskSupportedMultiplier b).comp (fixedDiskScalarHessian hα hα1 Complex.I Complex.I)

theorem fixedDiskPrincipalOperator_apply {α : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (a b f : FlatHolderData α 1) (z : ℂ) (hi : 0≤z.im) :
    (fixedDiskPrincipalOperator hα hα1 a b f).1 z =
      a.1 z * iteratedFDerivWithin ℝ 2
        (oddDiskComplexPotential hα hα1 (by norm_num : (0:ℝ)<3) f)
        {z : ℂ | 0≤z.im} z ![Complex.I,1]+
      b.1 z * iteratedFDerivWithin ℝ 2
        (oddDiskComplexPotential hα hα1 (by norm_num : (0:ℝ)<3) f)
        {z : ℂ | 0≤z.im} z ![Complex.I,Complex.I] := by
  change (halfDiskSupportedMultiplier a (fixedDiskScalarHessian hα hα1 Complex.I 1 f)).1 z+
    (halfDiskSupportedMultiplier b (fixedDiskScalarHessian hα hα1 Complex.I Complex.I f)).1 z=_
  by_cases hz : ‖z‖≤1
  · rw [halfDiskSupportedMultiplier_apply_upper_unit a _ z hz hi,
      halfDiskSupportedMultiplier_apply_upper_unit b _ z hz hi]
    rfl
  · have hz' : z∉closedBall (0:ℂ) 1 := by simpa using hz
    simp only [halfDiskSupportedMultiplier_apply,a.2 z hz',b.2 z hz',zero_mul,zero_add]

/-- Its smallness is proved from the actual coefficient norms and the
already constructed actual Dirichlet Hessian operator. -/
theorem fixedDiskPrincipalOperator_bound {α : ℝ≥0} (hα : 0<α) (hα1 : α<1) :
    ∃ C : ℝ,0<C ∧ ∀ a b : FlatHolderData α 1,
      ‖fixedDiskPrincipalOperator hα hα1 a b‖≤C*(‖a‖+‖b‖) := by
  let K : ℝ := ((1+(2:ℝ≥0)^(α:ℝ):ℝ≥0):ℝ)
  let H₁ := fixedDiskScalarHessian hα hα1 Complex.I 1
  let H₂ := fixedDiskScalarHessian hα hα1 Complex.I Complex.I
  have hK : 0≤K := NNReal.coe_nonneg _
  let C := 3*K*(‖H₁‖+‖H₂‖)+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a b
  have h1 := ContinuousLinearMap.opNorm_comp_le (halfDiskSupportedMultiplier a) H₁
  have h2 := ContinuousLinearMap.opNorm_comp_le (halfDiskSupportedMultiplier b) H₂
  have hm1 := halfDiskSupportedMultiplier_norm_le a
  have hm2 := halfDiskSupportedMultiplier_norm_le b
  change ‖halfDiskSupportedMultiplier a‖≤3*‖a‖*K at hm1
  change ‖halfDiskSupportedMultiplier b‖≤3*‖b‖*K at hm2
  have hb1 := h1.trans (mul_le_mul_of_nonneg_right hm1 (norm_nonneg H₁))
  have hb2 := h2.trans (mul_le_mul_of_nonneg_right hm2 (norm_nonneg H₂))
  have hs := (norm_add_le ((halfDiskSupportedMultiplier a).comp H₁)
    ((halfDiskSupportedMultiplier b).comp H₂)).trans (add_le_add hb1 hb2)
  change ‖fixedDiskPrincipalOperator hα hα1 a b‖≤_
  apply hs.trans
  calc
    _≤(3*‖a‖*K*‖H₁‖+3*‖b‖*K*‖H₂‖)+
      (3*K*‖a‖*‖H₂‖+3*K*‖b‖*‖H₁‖+‖a‖+‖b‖) :=
      le_add_of_nonneg_right (by positivity)
    _=C*(‖a‖+‖b‖) := by dsimp only [C]; ring

/-- A genuine inverse for the actual small principal perturbation, on the
supported Holder forcing space. The threshold precedes both coefficients;
no norm bound on an inverse or on the unknown Hessian is a premise. -/
theorem fixedDisk_small_principal_forcing_inverse {α : ℝ≥0}
    (hα : 0<α) (hα1 : α<1) :
    ∃ ε : ℝ,0<ε ∧ ∀ a b : FlatHolderData α 1,‖a‖+‖b‖≤ε →
      ∃ U : FlatHolderData α 1 →L[ℝ] FlatHolderData α 1,∀ g : FlatHolderData α 1,
        U g=g+fixedDiskPrincipalOperator hα hα1 a b (U g) ∧
        ‖U g‖≤2*‖g‖ ∧
        ∀ f : FlatHolderData α 1,
          f=g+fixedDiskPrincipalOperator hα hα1 a b f → f=U g := by
  obtain ⟨C,hC,hbound⟩ := fixedDiskPrincipalOperator_bound hα hα1
  let ε := 1/(2*C)
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro a b hab
  have hsmall : ‖fixedDiskPrincipalOperator hα hα1 a b‖≤(1/2:ℝ) := by
    calc
      _≤C*(‖a‖+‖b‖) := hbound a b
      _≤C*ε := mul_le_mul_of_nonneg_left hab hC.le
      _=1/2 := by dsimp [ε]; field_simp
  have hsmall' : ‖(ContinuousLinearMap.id ℝ (FlatHolderData α 1)).comp
      (fixedDiskPrincipalOperator hα hα1 a b)‖≤(1/2:ℝ) := by simpa using hsmall
  obtain ⟨U,hU⟩ := SharpInverse.closed_neumann_inverse
    (ContinuousLinearMap.id ℝ (FlatHolderData α 1))
    (fixedDiskPrincipalOperator hα hα1 a b) hsmall'
  exact ⟨U,by simpa only [ContinuousLinearMap.id_apply] using hU⟩

end RadialPower.SharpSchauder
