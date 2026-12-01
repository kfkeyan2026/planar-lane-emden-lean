import SharpRescaledCutoffC1
import SharpBoundedHolderFromC1
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped NNReal ENNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

/-- Compactly localizing a rescaled C1 coefficient that vanishes at zero
produces an actual supported Holder coefficient with norm O(t). The
constant precedes every scale and no derivative bound is an input. -/
theorem rescaled_cutoff_holder_coefficient {α : ℝ≥0} (hα1 : α≤1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0=0) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0<t → t≤1 →
      ∃ a : supportedHolderSubmodule (X:=ℂ) α (tsupport η),
        (∀ z : ℂ,a.1 z=η z*f (t*z.re)) ∧ ‖a‖≤C*t := by
  obtain ⟨D,hD,hbound⟩ := compact_cutoff_rescaled_C1_bound hη hc hf hf0
  refine ⟨4*D,by positivity,?_⟩
  intro t ht ht1
  obtain ⟨hg,_hgc,hgBound⟩ := hbound t ht ht1
  have hn : ∀ z : ℂ, ‖η z*f (t*z.re)‖+
      ‖fderiv ℝ (fun w : ℂ=>η w*f (t*w.re)) z‖≤D*t := by
    simpa only [Real.norm_eq_abs] using hgBound
  let G := boundedHolderOfC1 hα1 hg (by positivity : 0≤D*t) hn
  have hs : G∈supportedHolderSubmodule (X:=ℂ) α (tsupport η) := by
    intro z hz
    change η z*f (t*z.re)=0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  refine ⟨⟨G,hs⟩,fun _=>rfl,?_⟩
  change ‖G‖≤(4*D)*t
  calc
    ‖G‖≤4*(D*t) := boundedHolderOfC1_norm_le hα1 hg (by positivity) hn
    _=(4*D)*t := by ring

/-- In tangent-aligned graph coordinates both principal perturbation
coefficients, slope and squared slope, become genuinely small in the fixed
Holder Banach space after rescaling. -/
theorem rescaled_graph_slope_holder_small {α : ℝ≥0} (hα1 : α≤1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ0 : deriv χ 0=0) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0<t → t≤1 →
      ∃ a b : supportedHolderSubmodule (X:=ℂ) α (tsupport η),
        (∀ z : ℂ,a.1 z=η z*deriv χ (t*z.re)) ∧
        (∀ z : ℂ,b.1 z=η z*(deriv χ (t*z.re))^2) ∧
        ‖a‖+‖b‖≤C*t := by
  have hd : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  obtain ⟨C₁,hC₁,hfirst⟩ := rescaled_cutoff_holder_coefficient hα1 hη hc hd hχ0
  obtain ⟨C₂,hC₂,hsecond⟩ := rescaled_cutoff_holder_coefficient hα1 hη hc
    (hd.pow 2) (by simp only [hχ0,zero_pow (by norm_num : 2≠0)])
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro t ht ht1
  obtain ⟨a,ha,haBound⟩ := hfirst t ht ht1
  obtain ⟨b,hb,hbBound⟩ := hsecond t ht ht1
  exact ⟨a,b,ha,hb,(add_le_add haBound hbBound).trans_eq (add_mul C₁ C₂ t).symm⟩

end RadialPower.SharpSchauder
