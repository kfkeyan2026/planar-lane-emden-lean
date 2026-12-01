import PaperBoundedGreenOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GreenOperator
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane
variable (D : PlanarPDE.Domain)
local notation "μ" => volume.restrict D.region
variable (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)

/-- Uniform bounded-source C1 control is derived on the complete L-infinity
Banach space. Archon's verified value-to-first-jet continuity and actual
closed C1 representatives remove every assumed derivative bound. -/
theorem boundedGreenOperator_uniform_C1 :
    ∃ C > 0, ∀ (f : Lp ℝ ∞ μ) (x : E), x∈closure D.region →
      |potential D hg f x|+
        ‖fderivWithin ℝ (potential D hg f) (closure D.region) x‖≤C*‖f‖ := by
  let u (f : Lp ℝ ∞ μ) := potential D hg f
  let G := boundedGreenOperator D hg
  have he (f : Lp ℝ ∞ μ) (x : closure D.region) : G f x=u f x :=
    boundedGreenOperator_apply D hg f x
  have hadd : ∀ f g, EqOn (u (f+g)) (u f+u g) (closure D.region) := by
    intro f g x hx
    simp only [Pi.add_apply,←he _ ⟨x,hx⟩,map_add,BoundedContinuousFunction.add_apply]
  have hsmul : ∀ (t : ℝ) f, EqOn (u (t • f)) (t • u f) (closure D.region) := by
    intro t f x hx
    simp only [Pi.smul_apply,←he _ ⟨x,hx⟩,map_smul,BoundedContinuousFunction.smul_apply,smul_eq_mul]
  have hC (f : Lp ℝ ∞ μ) := boundedGreenOperator_closed_C1 D hg f
  have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg
  have hval (x : E) (hx : x∈closure D.region) : Continuous (fun f => u f x) := by
    have hv : Continuous (fun f => G f ⟨x,hx⟩) :=
      ((BoundedContinuousFunction.evalCLM ℝ (⟨x,hx⟩ : closure D.region)).comp G).continuous
    exact hv.congr (fun f => he f ⟨x,hx⟩)
  have hj := SchauderBridge.closed_first_jet_continuous_of_values D.isOpen hUD u hadd hsmul hC hval
  let L (x : closure D.region) : (Lp ℝ ∞ μ) →L[ℝ] (E [×1]→L[ℝ] ℝ) :=
    { toLinearMap :=
        { toFun := fun f => iteratedFDerivWithin ℝ 1 (u f) (closure D.region) x
          map_add' := fun f g => by
            rw [iteratedFDerivWithin_congr (hadd f g) x.property 1]
            exact iteratedFDerivWithin_add_apply (hC f x x.property) (hC g x x.property) hUD x.property
          map_smul' := fun t f => by
            rw [iteratedFDerivWithin_congr (hsmul t f) x.property 1]
            exact iteratedFDerivWithin_const_smul_apply (hC f x x.property) hUD x.property }
      cont := hj x x.property }
  have hpoint : ∀ f, ∃ M : ℝ, ∀ x : closure D.region, ‖L x f‖≤M := by
    intro f
    obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn
      ((hC f).continuousOn_iteratedFDerivWithin le_rfl hUD)
    exact ⟨M,fun x => hM x x.property⟩
  obtain ⟨M,hM⟩ := banach_steinhaus (g:=L) hpoint
  refine ⟨‖G‖+|M|+1,by positivity,?_⟩
  intro f x hx
  have hv : |u f x|≤‖G‖*‖f‖ := by
    rw [←he f ⟨x,hx⟩,←Real.norm_eq_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (G.le_opNorm f)
  have hd : ‖fderivWithin ℝ (u f) (closure D.region) x‖ ≤ |M| * ‖f‖ := by
    have hh := ((L ⟨x,hx⟩).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((hM ⟨x,hx⟩).trans (le_abs_self M)) (norm_nonneg f))
    change ‖iteratedFDerivWithin ℝ 1 (u f) (closure D.region) x‖ ≤ |M| * ‖f‖ at hh
    simpa only [norm_iteratedFDerivWithin_one (u f) (hUD x hx)] using hh
  change |u f x|+‖fderivWithin ℝ (u f) (closure D.region) x‖≤(‖G‖+|M|+1)*‖f‖
  nlinarith [norm_nonneg f]

end PlanarArxiv.GreenOperator
