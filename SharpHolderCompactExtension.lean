import DifferentialGeometry.Analysis.Schauder.Holder.GlobalExtension
import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity
import DifferentialGeometry.Analysis.Schauder.Holder.Localization
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Metric
open scoped NNReal ENNReal
open DifferentialGeometry.Analysis.Schauder

namespace RadialPower.SharpSchauder

abbrev E := EuclideanSpace ℝ (Fin 2)

theorem exists_compact_holder_extension {S : Set E} (hS : IsCompact S)
    {f : E → ℝ} {α K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : HolderOnWith K α f S) :
    ∃ g : E → ℝ, ∃ C : ℝ≥0,
      HasCompactSupport g ∧ HolderWith C α g ∧ EqOn g f S := by
  classical
  obtain ⟨B, hB⟩ :=
    exists_norm_bound_of_continuousOn_isCompact hS (hf.continuousOn hα)
  have hfB : MapsTo f S (Icc (-(B : ℝ)) (B : ℝ)) := by
    intro x hx
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hB x hx)
  obtain ⟨u, hu, heu, huB⟩ :=
    hf.extend_real_Icc hα1 (neg_le_self B.coe_nonneg) hfB
  have hunorm : ∀ x, ‖u x‖ ≤ (B : ℝ) := by
    intro x
    simpa only [Real.norm_eq_abs] using abs_le.mpr (huB x)

  obtain ⟨R, hR, hball⟩ :=
    hS.isBounded.subset_closedBall_lt 0 (0 : E)
  let χ : ContDiffBump (0 : E) :=
    ⟨R, 2 * R, hR, by linarith⟩
  have hχsmooth : ContDiff ℝ 1 (fun x : E => χ x) := χ.contDiff
  obtain ⟨M, L, hχnorm, hχholder⟩ :=
    exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
      hχsmooth χ.hasCompactSupport hα1

  have hproduct :
      HolderWith (M * K + B * L) α (fun x : E => χ x * u x) := by
    convert! holderWith_smul_of_norm_le hχholder hu hχnorm hunorm using 1

  have hsupp :
      Function.support (fun x : E => χ x * u x) ⊆
        Function.support (fun x : E => χ x) := by
    intro x hx
    change χ x ≠ 0
    intro hzero
    apply hx
    change χ x * u x = 0
    rw [hzero, zero_mul]

  have hcompact : HasCompactSupport (fun x : E => χ x * u x) := by
    change IsCompact (closure (Function.support (fun x : E => χ x * u x)))
    have hχcompact :
        IsCompact (closure (Function.support (fun x : E => χ x))) :=
      χ.hasCompactSupport
    exact hχcompact.of_isClosed_subset isClosed_closure (closure_mono hsupp)

  refine ⟨fun x => χ x * u x, M * K + B * L, hcompact, hproduct, ?_⟩
  intro x hx
  change χ x * u x = f x
  rw [χ.one_of_mem_closedBall (hball hx), one_mul, heu hx]

end RadialPower.SharpSchauder
