import GreenQuotientBoundedNorm
import PDEEnergyKernelInterface

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarPDE.GreenQuotient
open RadialPower.SignedGreen RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual bounded-source inverse has a closed-domain uniform norm
bound in the source Lr norm. This includes every r=(p+1)/p, p≥2. -/
theorem actual_boundedGreenOperator_has_source_norm_bound {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hD : 0 < D) (hr : 1 < r) (hr2 : r ≤ 2)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenOperator hΩ hb hg f‖ ≤
        C * ‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) f‖ := by
  let t := Real.conjExponent r
  have hrt : r.HolderConjugate t := Real.HolderConjugate.conjExponent hr
  have ht : 2 ≤ t := by
    rw [hrt.conjugate_eq]
    apply (le_div_iff₀ (by linarith : 0 < r-1)).mpr
    linarith
  obtain ⟨C,hC,hkernel⟩ := PlanarPDE.EnergyGrowth.logarithmic_kernel_holder_data hD
  refine ⟨C*t/(2*Real.pi),by positivity,?_⟩
  intro f
  have ha : MemLp (fun x => |f x|) ∞ (volume.restrict Ω) := (Lp.memLp f).norm
  have hA := boundedDirichletRep_spec hΩ hb hg (fun x => |f x|) ha
  have hpot := bounded_weak_dirichlet_le_logarithmic_potential hΩ hb hD
    (M := (eLpNorm (fun x => |f x|) ∞ (volume.restrict Ω)).toReal)
    ENNReal.toReal_nonneg (fun x hx y hy => (hdiam x hx y hy).le)
    (ha.integrable (by simp)) (memLp_top_ae_abs_bound ha)
    (fun x _ => abs_nonneg (f x)) hA.2.1
    (hA.1.mono subset_closure) hA.1.continuousOn hA.2.2.1
  have habs := boundedDirichletRep_abs_le hΩ hb hg (Lp.memLp f)
  have hfr : MemLp (f : E → ℝ) (ENNReal.ofReal r) (volume.restrict Ω) :=
    (Lp.memLp f).mono_exponent le_top
  have hfroot : (∫ y in Ω, |f y|^r)^(1/r) =
      ‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) f‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (linftyInclusion_coeFn _ _ f),
      toReal_eLpNorm hfr.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by simp [show 0 < r by linarith])
        (by simp) hfr.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ r)]
    simp only [Real.norm_eq_abs,one_div]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  obtain ⟨hk0,hk,hkb⟩ := hkernel Ω x t ht hΩ.measurableSet (by
    intro y hy
    simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hdiam x x.property y hy)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hrt.symm hk0
    (Eventually.of_forall fun y => abs_nonneg (f y)) hk hfr.norm
  rw [hfroot] at hholder
  have hbnd := hholder.trans (mul_le_mul_of_nonneg_right hkb (norm_nonneg _))
  have heq : (∫ y in Ω, (Real.log (D/‖(x:E)-y‖)/(2*Real.pi))*|f y|) =
      (∫ y in Ω, Real.log (D/‖(x:E)-y‖)*|f y|)/(2*Real.pi) := by
    simp_rw [div_mul_eq_mul_div]
    exact integral_div _ _
  have hh := (habs x x.property).trans (hpot x x.property).2
  rw [heq] at hh
  change |boundedDirichletRep hΩ hb hg f (Lp.memLp f) x| ≤ _
  exact hh.trans ((div_le_div_of_nonneg_right hbnd (by positivity)).trans_eq (by ring))

end PlanarPDE.GreenQuotient
