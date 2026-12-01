import GreenQuotientLpExtension

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarPDE.LeastEnergy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}

def lpAbs (f : Lp ℝ p μ) : Lp ℝ p μ := Lp.posPart f + Lp.negPart f

theorem lpAbs_coeFn (f : Lp ℝ p μ) : (lpAbs f : X → ℝ) =ᵐ[μ] fun x => |f x| := by
  filter_upwards [Lp.coeFn_add (Lp.posPart f) (Lp.negPart f),
    Lp.coeFn_posPart f,Lp.coeFn_negPart_eq_max f] with x ha hp hn
  change (Lp.posPart f+Lp.negPart f) x = |f x|
  rw [ha,Pi.add_apply,hp,hn]
  rcases le_total 0 (f x) with hx | hx
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg hx,add_zero]
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),abs_of_nonpos hx,zero_add]

theorem lpAbs_nonneg (f : Lp ℝ p μ) : ∀ᵐx∂μ,0 ≤ lpAbs f x :=
  (lpAbs_coeFn f).mono (fun x hx => hx.symm ▸ abs_nonneg (f x))

theorem lpAbs_norm (f : Lp ℝ p μ) : ‖lpAbs f‖ = ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (lpAbs_coeFn f)]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_abs]

theorem lpAbs_continuous [Fact (1 ≤ p)] : Continuous (lpAbs : Lp ℝ p μ → Lp ℝ p μ) :=
  Lp.continuous_posPart.add Lp.continuous_negPart

theorem lpAbs_inclusion [IsFiniteMeasure μ] [Fact (1 ≤ p)] (f : Lp ℝ ∞ μ) :
    lpAbs (PlanarPDE.GreenQuotient.linftyInclusion μ p f) =
      PlanarPDE.GreenQuotient.linftyInclusion μ p (lpAbs f) := by
  apply Lp.ext
  filter_upwards [lpAbs_coeFn (PlanarPDE.GreenQuotient.linftyInclusion μ p f),
    PlanarPDE.GreenQuotient.linftyInclusion_coeFn μ p f,
    PlanarPDE.GreenQuotient.linftyInclusion_coeFn μ p (lpAbs f),lpAbs_coeFn f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]

end PlanarPDE.LeastEnergy
