import GreenQuotientYoungIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PlanarPDE.GreenQuotient
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem young_eLpNorm {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s) (hexp : 1+1/s = 1/r+1/h) :
    eLpNorm (fun x : E => ∫ y, f y*g (x-y)) (ENNReal.ofReal s) volume ≤
      eLpNorm f (ENNReal.ofReal r) volume * eLpNorm g (ENNReal.ofReal h) volume := by
  have hs0 : 0 < s := by linarith
  have ht := young_convolution_lintegral_root hf.enorm hg.enorm hr hh hs hrs hhs hexp
  have hp (x : E) : ‖∫ y, f y*g (x-y)‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ*‖g (x-y)‖ₑ := by
    simpa only [enorm_mul] using enorm_integral_le_lintegral_enorm (fun y => f y*g (x-y))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hs0]) (by simp),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr]) (by simp),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hh]) (by simp),
    ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hh.le]
  exact (ENNReal.rpow_le_rpow
    (lintegral_mono fun x => ENNReal.rpow_le_rpow (hp x) hs0.le)
    (by positivity : 0 ≤ 1/s)).trans ht

theorem young_memLp {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s) (hexp : 1+1/s = 1/r+1/h)
    (hfr : MemLp f (ENNReal.ofReal r) volume)
    (hgh : MemLp g (ENNReal.ofReal h) volume) :
    MemLp (fun x : E => ∫ y, f y*g (x-y)) (ENNReal.ofReal s) volume := by
  have hm : StronglyMeasurable (fun xy : E × E => f xy.2*g (xy.1-xy.2)) :=
    (by fun_prop : Measurable (fun xy : E × E => f xy.2*g (xy.1-xy.2))).stronglyMeasurable
  refine ⟨hm.integral_prod_right'.aestronglyMeasurable, ?_⟩
  exact (young_eLpNorm hf hg hr hh hs hrs hhs hexp).trans_lt
    (ENNReal.mul_lt_top hfr.2 hgh.2)

theorem young_lpNorm {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s) (hexp : 1+1/s = 1/r+1/h)
    (hfr : MemLp f (ENNReal.ofReal r) volume)
    (hgh : MemLp g (ENNReal.ofReal h) volume) :
    lpNorm (fun x : E => ∫ y, f y*g (x-y)) (ENNReal.ofReal s) volume ≤
      lpNorm f (ENNReal.ofReal r) volume * lpNorm g (ENNReal.ofReal h) volume := by
  have hc := young_memLp hf hg hr hh hs hrs hhs hexp hfr hgh
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hfr.eLpNorm_ne_top hgh.eLpNorm_ne_top)
    (young_eLpNorm hf hg hr hh hs hrs hhs hexp)
  simpa only [ENNReal.toReal_mul, toReal_eLpNorm hc.aestronglyMeasurable,
    toReal_eLpNorm hfr.aestronglyMeasurable, toReal_eLpNorm hgh.aestronglyMeasurable] using hb

end PlanarPDE.GreenQuotient
