import SharpSupportedHolder
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped NNReal ENNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

/-- A genuine global C1 bound controls the Holder Banach gauge with the
same small factor, uniformly for exponents at most one. -/
theorem boundedHolder_C1_gauge_le {α : ℝ≥0} (hα1 : α≤1)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0≤M)
    (hb : ∀ z, ‖g z‖+‖fderiv ℝ g z‖≤M) :
    eHolderGauge α g≤ENNReal.ofReal (4*M) := by
  let B : ℝ≥0 := ⟨M,hM⟩
  have hval (z : ℂ) : ‖g z‖≤B := by
    change ‖g z‖≤M
    linarith [hb z,norm_nonneg (fderiv ℝ g z)]
  have hlip : LipschitzWith B g := lipschitzWith_of_nnnorm_fderiv_le
    (hg.differentiable (by norm_num)) (fun z=>by
      rw [← NNReal.coe_le_coe]
      change ‖fderiv ℝ g z‖≤M
      linarith [hb z,norm_nonneg (g z)])
  have hh : HolderWith (B+2*B) α g := by
    have ht := holderWith_restrict_of_norm_le_of_lipschitzOnWith
      (s:=univ) (epsilon:=1) (by norm_num) hα1 (fun z _=>hval z) hlip.lipschitzOnWith
    have hs := HolderWith.restrict_iff.mp ht
    intro x y
    simpa only [NNReal.one_rpow,mul_one,div_one] using hs x (mem_univ _) y (mem_univ _)
  have hs : eSupNormOn univ g≤(B:ℝ≥0∞) := by
    rw [eSupNormOn_le]
    intro x _
    exact (ENNReal.ofReal_le_ofReal (hval x)).trans_eq ENNReal.ofReal_coe_nnreal
  calc
    eHolderGauge α g≤(B:ℝ≥0∞)+((B+2*B:ℝ≥0):ℝ≥0∞) := add_le_add hs hh.eHolderNorm_le
    _=((B+(B+2*B):ℝ≥0):ℝ≥0∞) := (ENNReal.coe_add _ _).symm
    _=((4*B:ℝ≥0):ℝ≥0∞) := by congr 1; ring
    _=ENNReal.ofReal (4*M) := by rw [← ENNReal.ofReal_coe_nnreal]; rfl

def boundedHolderOfC1 {α : ℝ≥0} (hα1 : α≤1)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0≤M)
    (hb : ∀ z, ‖g z‖+‖fderiv ℝ g z‖≤M) :
    BoundedHolderSpace (X:=ℂ) (F:=ℝ) α :=
  ⟨g,ne_top_of_le_ne_top ENNReal.ofReal_ne_top (boundedHolder_C1_gauge_le hα1 hg hM hb)⟩

theorem boundedHolderOfC1_apply {α : ℝ≥0} (hα1 : α≤1)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0≤M)
    (hb : ∀ z, ‖g z‖+‖fderiv ℝ g z‖≤M) (z : ℂ) :
    boundedHolderOfC1 hα1 hg hM hb z=g z := rfl

theorem boundedHolderOfC1_norm_le {α : ℝ≥0} (hα1 : α≤1)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0≤M)
    (hb : ∀ z, ‖g z‖+‖fderiv ℝ g z‖≤M) :
    ‖boundedHolderOfC1 hα1 hg hM hb‖≤4*M := by
  change (eHolderGauge α g).toReal≤4*M
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (boundedHolder_C1_gauge_le hα1 hg hM hb)
  simpa only [ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤4*M)] using h

end RadialPower.SharpSchauder
