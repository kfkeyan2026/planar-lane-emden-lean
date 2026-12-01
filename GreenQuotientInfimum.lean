import GreenQuotientLpDirichlet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient

section NormQuotient
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The original quotient over every nonzero vector in the complete source
space, with no bounded-source restriction. -/
def normQuotientInf (T : X →L[ℝ] Y) : ℝ :=
  sInf ((fun f : X => ‖f‖ / ‖T f‖) '' {f | f ≠ 0})

theorem normQuotientInf_le_trial (T : X →L[ℝ] Y) {f : X} (hf : f ≠ 0) :
    normQuotientInf T ≤ ‖f‖ / ‖T f‖ := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨g,_hg,rfl⟩
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact ⟨f,hf,rfl⟩

theorem normQuotientInf_lower (T : X →L[ℝ] Y) (hT : Function.Injective T)
    {C : ℝ} (hC : 0 < C) (hbound : ∀f, ‖T f‖ ≤ C*‖f‖)
    {f : X} (hf : f ≠ 0) : 1/C ≤ normQuotientInf T := by
  unfold normQuotientInf
  refine le_csInf (s := (fun g : X => ‖g‖/‖T g‖) '' {g | g ≠ 0}) ?_ ?_
  · exact ⟨‖f‖/‖T f‖,f,hf,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  have hTg : 0 < ‖T g‖ := norm_pos_iff.mpr (fun hz => hg (hT (hz.trans T.map_zero.symm)))
  apply (div_le_div_iff₀ hC hTg).mpr
  simpa only [one_mul,mul_comm] using hbound g

end NormQuotient

open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual Green quotient on the full Lr space, using the continuous
extension of the same zero-Dirichlet inverse. -/
def greenQuotient {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] : ℝ :=
  normQuotientInf (greenLpOperator hΩ hb hg r s)

theorem greenQuotient_lower {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖ ≤ C * ‖linftyInclusion (volume.restrict Ω) r f‖)
    {f : Lp ℝ r (volume.restrict Ω)} (hf : f ≠ 0) :
    1/C ≤ greenQuotient hΩ hb hg r s := by
  apply normQuotientInf_lower _
    (greenLpOperator_injective hΩ hb hg r s hr ⟨C,hbound⟩) hC _ hf
  intro g
  exact ((greenLpOperator hΩ hb hg r s).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right
      (greenLpOperator_norm_le hΩ hb hg r s hr hC.le hbound) (norm_nonneg g))

theorem greenQuotient_le_bounded_trial {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
    (hbound : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖ ≤ C * ‖linftyInclusion (volume.restrict Ω) r f‖)
    (f : Lp ℝ ∞ (volume.restrict Ω))
    (hf : linftyInclusion (volume.restrict Ω) r f ≠ 0) :
    greenQuotient hΩ hb hg r s ≤
      ‖linftyInclusion (volume.restrict Ω) r f‖ / ‖boundedGreenToLp hΩ hb hg s f‖ := by
  have hh := normQuotientInf_le_trial (greenLpOperator hΩ hb hg r s) hf
  rwa [greenLpOperator_on_bounded hΩ hb hg r s hr hbound] at hh

end PlanarPDE.GreenQuotient
