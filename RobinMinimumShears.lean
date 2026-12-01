import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace PlanarPDE.RobinMinimum

def verticalShear (f : ℝ → ℝ) (hf : Continuous f) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1,z.2+f z.1)
  invFun z := (z.1,z.2-f z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst))

def horizontalShear (f : ℝ → ℝ) (hf : Continuous f) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1+f z.2,z.2)
  invFun z := (z.1-f z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := (continuous_fst.add (hf.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (hf.comp continuous_snd)).prodMk continuous_snd

@[simp] theorem verticalShear_apply (f : ℝ → ℝ) (hf : Continuous f) (z : ℝ × ℝ) :
    verticalShear f hf z = (z.1,z.2+f z.1) := rfl
@[simp] theorem verticalShear_symm_apply (f : ℝ → ℝ) (hf : Continuous f) (z : ℝ × ℝ) :
    (verticalShear f hf).symm z = (z.1,z.2-f z.1) := rfl
@[simp] theorem horizontalShear_apply (f : ℝ → ℝ) (hf : Continuous f) (z : ℝ × ℝ) :
    horizontalShear f hf z = (z.1+f z.2,z.2) := rfl
@[simp] theorem horizontalShear_symm_apply (f : ℝ → ℝ) (hf : Continuous f) (z : ℝ × ℝ) :
    (horizontalShear f hf).symm z = (z.1-f z.2,z.2) := rfl

theorem verticalShear_measurePreserving (f : ℝ → ℝ) (hf : Continuous f) :
    MeasurePreserving (verticalShear f hf) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y : ℝ => y+f x)
    (measurable_snd.add (hf.measurable.comp measurable_fst))
    (Eventually.of_forall fun x => (measurePreserving_add_right volume (f x)).map_eq)

theorem horizontalShear_measurePreserving (f : ℝ → ℝ) (hf : Continuous f) :
    MeasurePreserving (horizontalShear f hf) volume volume := by
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume))
  exact hs.comp ((verticalShear_measurePreserving f hf).comp hs)

theorem verticalShear_symm_measurePreserving (f : ℝ → ℝ) (hf : Continuous f) :
    MeasurePreserving (verticalShear f hf).symm volume volume := by
  change MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.2-f z.1)) volume volume
  convert! verticalShear_measurePreserving (-f) hf.neg using 1

theorem horizontalShear_symm_measurePreserving (f : ℝ → ℝ) (hf : Continuous f) :
    MeasurePreserving (horizontalShear f hf).symm volume volume := by
  change MeasurePreserving (fun z : ℝ × ℝ => (z.1-f z.2,z.2)) volume volume
  convert! horizontalShear_measurePreserving (-f) hf.neg using 1

theorem verticalShear_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (verticalShear f hf.continuous) ∧
      ContDiff ℝ ∞ (verticalShear f hf.continuous).symm :=
  ⟨contDiff_fst.prodMk (contDiff_snd.add (hf.comp contDiff_fst)),
   contDiff_fst.prodMk (contDiff_snd.sub (hf.comp contDiff_fst))⟩

theorem horizontalShear_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (horizontalShear f hf.continuous) ∧
      ContDiff ℝ ∞ (horizontalShear f hf.continuous).symm :=
  ⟨(contDiff_fst.add (hf.comp contDiff_snd)).prodMk contDiff_snd,
   (contDiff_fst.sub (hf.comp contDiff_snd)).prodMk contDiff_snd⟩

theorem verticalShear_lipschitz {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    (∃ L, LipschitzWith L (verticalShear f hf.continuous)) ∧
    (∃ L, LipschitzWith L (verticalShear f hf.continuous).symm) :=
  ⟨⟨_,LipschitzWith.prod_fst.prodMk
    (LipschitzWith.prod_snd.add (hf.comp LipschitzWith.prod_fst))⟩,
   ⟨_,LipschitzWith.prod_fst.prodMk
    (LipschitzWith.prod_snd.sub (hf.comp LipschitzWith.prod_fst))⟩⟩

theorem horizontalShear_lipschitz {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    (∃ L, LipschitzWith L (horizontalShear f hf.continuous)) ∧
    (∃ L, LipschitzWith L (horizontalShear f hf.continuous).symm) :=
  ⟨⟨_,(LipschitzWith.prod_fst.add (hf.comp LipschitzWith.prod_snd)).prodMk
    LipschitzWith.prod_snd⟩,
   ⟨_,(LipschitzWith.prod_fst.sub (hf.comp LipschitzWith.prod_snd)).prodMk
    LipschitzWith.prod_snd⟩⟩

end PlanarPDE.RobinMinimum
