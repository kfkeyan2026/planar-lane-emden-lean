import PaperGreenReciprocity
import ReducedKernelReciprocitySymmetry

/-! Symmetry of the actual Perron Green kernel on the original C2 domain.
The fixed auxiliary exponents 3/2 and 3 are used only to test the linear
Green operator and impose no condition on the manuscript's nonlinear exponents. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy
open scoped ENNReal Topology ContDiff

namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain)
variable (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)

/-- Genuine integrable reciprocity for continuous compact test functions. -/
theorem compact_test_reciprocity (f g : P → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg' : Continuous g) (hgc : HasCompactSupport g) :
    IntegrableOn (fun x => f x * (∫ y in D.region, g y * K D hg (x,y))) D.region ∧
    IntegrableOn (fun x => g x * (∫ y in D.region, f y * K D hg (x,y))) D.region ∧
    (∫ x in D.region, f x * (∫ y in D.region, g y * K D hg (x,y))) =
      ∫ x in D.region, g x * (∫ y in D.region, f y * K D hg (x,y)) := by
  let μ := volume.restrict D.region
  let r : ENNReal := ENNReal.ofReal (((2 : ℝ)+1)/2)
  let t : ENNReal := ENNReal.ofReal ((2 : ℝ)+1)
  let : Fact (1 ≤ r) := ⟨by norm_num [r]⟩
  let : Fact (1 ≤ t) := ⟨by norm_num [t]⟩
  have hconj : (((2 : ℝ)+1)/2).HolderConjugate ((2 : ℝ)+1) := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  let : ENNReal.HolderConjugate r t := hconj.ennrealOfReal
  let : ENNReal.HolderConjugate t r := hconj.symm.ennrealOfReal
  have hfL : MemLp f r μ := (hf.memLp_of_hasCompactSupport hfc).restrict D.region
  have hgL : MemLp g r μ := (hg'.memLp_of_hasCompactSupport hgc).restrict D.region
  let F : Lp ℝ r μ := hfL.toLp f
  let G : Lp ℝ r μ := hgL.toLp g
  let T := operator D hg (p := 2) (q := 2) (by norm_num) (by norm_num)
  have heF : (F : P → ℝ) =ᵐ[μ] f := hfL.coeFn_toLp
  have heG : (G : P → ℝ) =ᵐ[μ] g := hgL.coeFn_toLp
  have heTF : ((T F : Lp ℝ t μ) : P → ℝ) =ᵐ[μ] potential D hg f :=
    (operator_ae D hg (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 2) F).trans
      (Eventually.of_forall fun x => potential_congr D hg heF x)
  have heTG : ((T G : Lp ℝ t μ) : P → ℝ) =ᵐ[μ] potential D hg g :=
    (operator_ae D hg (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 2) G).trans
      (Eventually.of_forall fun x => potential_congr D hg heG x)
  have hpf : MemLp (potential D hg f) t μ := (memLp_congr_ae heTF).mp (Lp.memLp (T F))
  have hpg : MemLp (potential D hg g) t μ := (memLp_congr_ae heTG).mp (Lp.memLp (T G))
  have hinner (a : P → ℝ) (x : P) :
      (∫ y in D.region, a y * K D hg (x,y)) = potential D hg a x :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  simp_rw [hinner]
  refine ⟨hfL.integrable_mul hpg, hgL.integrable_mul hpf, ?_⟩
  have hrec := reciprocity D hg (p := 2) (q := 2)
    (by norm_num) (by norm_num) F G
  rw [realLpPairing_apply,realLpPairing_apply] at hrec
  calc
    _ = ∫ x, F x * (T G) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [heF,heTG] with x hx hy
      exact congrArg₂ (· * ·) hx.symm hy.symm
    _ = ∫ x, (T F) x * G x ∂μ := hrec.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [heTF,heG] with x hx hy
      exact (congrArg₂ (· * ·) hx hy).trans (mul_comm _ _)

theorem measurable_kernel_symmetric {x y : P}
    (hx : x ∈ D.region) (hy : y ∈ D.region) (hne : x ≠ y) :
    K D hg (x,y) = K D hg (y,x) := by
  apply RadialPower.ReducedEquations.reducedKernelReciprocitySymmetry D.isOpen
    (K := K D hg) _ _ hx hy hne
  · have hc : ContinuousOn (fun z : P × P => Perron.green D hg z.1 z.2)
        (offDiagonal D) :=
      fun z hz => (Perron.green_C1 D hg hz.1 hz.2.1 hz.2.2).continuousAt.continuousWithinAt
    apply hc.congr
    intro z hz
    exact indicator_of_mem hz _
  · intro f g hf hfc _hfs hg' hgc _hgs
    exact compact_test_reciprocity D hg f g hf hfc hg' hgc

end PlanarArxiv.GreenOperator

namespace PlanarArxiv.Perron
local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- Symmetry is derived for the actual Perron kernel, including its total
diagonal convention; it is not an assumed Green-kernel property. -/
theorem green_symmetric (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x y : P} (hx : x ∈ D.region) (hy : y ∈ D.region) :
    green D hg x y=green D hg y x := by
  by_cases hne : x=y
  · subst y
    rfl
  · have h := GreenOperator.measurable_kernel_symmetric D hg hx hy hne
    simpa [GreenOperator.K,GreenOperator.offDiagonal,hx,hy,hne,Ne.symm hne] using h

end PlanarArxiv.Perron
