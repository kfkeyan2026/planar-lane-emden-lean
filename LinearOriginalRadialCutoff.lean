import GeometricConfigurationRadius
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

def originalRadialBump (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : ℝ) :=
  ⟨ρ,2*ρ,hρ,by linarith⟩

def originalRadialCutoff (ρ : ℝ) (hρ : 0 < ρ) : ℝ → ℝ := originalRadialBump ρ hρ

theorem originalRadialCutoff_contDiff (ρ : ℝ) (hρ : 0 < ρ) {n : ℕ∞} :
    ContDiff ℝ n (originalRadialCutoff ρ hρ) := (originalRadialBump ρ hρ).contDiff

theorem originalRadialCutoff_hasCompactSupport (ρ : ℝ) (hρ : 0 < ρ) :
    HasCompactSupport (originalRadialCutoff ρ hρ) := (originalRadialBump ρ hρ).hasCompactSupport

theorem originalRadialCutoff_mem_Icc (ρ : ℝ) (hρ : 0 < ρ) (s : ℝ) :
    originalRadialCutoff ρ hρ s ∈ Icc (0 : ℝ) 1 :=
  ⟨(originalRadialBump ρ hρ).nonneg,(originalRadialBump ρ hρ).le_one⟩

theorem originalRadialCutoff_abs_le (ρ : ℝ) (hρ : 0 < ρ) (s : ℝ) :
    |originalRadialCutoff ρ hρ s| ≤ 1 := by
  rw [abs_of_nonneg (originalRadialCutoff_mem_Icc ρ hρ s).1]
  exact (originalRadialCutoff_mem_Icc ρ hρ s).2

theorem originalRadialCutoff_one {ρ s : ℝ} (hρ : 0 < ρ) (hs : |s| ≤ ρ) :
    originalRadialCutoff ρ hρ s = 1 := by
  apply (originalRadialBump ρ hρ).one_of_mem_closedBall
  simpa only [mem_closedBall,Real.dist_eq,sub_zero,originalRadialBump] using hs

theorem originalRadialCutoff_near_zero (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ s in 𝓝 (0 : ℝ),originalRadialCutoff ρ hρ s = 1 :=
  (originalRadialBump ρ hρ).eventuallyEq_one

theorem originalRadialCutoff_zero {ρ s : ℝ} (hρ : 0 < ρ) (hs : 2*ρ ≤ s) :
    originalRadialCutoff ρ hρ s = 0 := by
  apply (originalRadialBump ρ hρ).zero_of_le_dist
  change 2*ρ ≤ dist s 0
  simpa only [Real.dist_eq,sub_zero] using hs.trans (le_abs_self s)

/-- Actual original-scale cutoff: one on radial distances at most rho,
zero from 2 rho onwards. The 3 rho support condition used by some helpers
follows from this stronger original condition. -/
theorem exists_original_radial_cutoff {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ χ : ℝ → ℝ,ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ s,χ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s,|χ s| ≤ 1) ∧
      (∀ s,0 ≤ s → s ≤ ρ → χ s = 1) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),χ s = 1) ∧
      (∀ s,2*ρ ≤ s → χ s = 0) ∧ (∀ s,3*ρ ≤ s → χ s = 0) := by
  refine ⟨originalRadialCutoff ρ hρ,originalRadialCutoff_contDiff ρ hρ,
    originalRadialCutoff_contDiff ρ hρ,originalRadialCutoff_hasCompactSupport ρ hρ,
    originalRadialCutoff_mem_Icc ρ hρ,originalRadialCutoff_abs_le ρ hρ,?_,
    originalRadialCutoff_near_zero ρ hρ,fun _ hs => originalRadialCutoff_zero hρ hs,?_⟩
  · intro s hs hsρ
    exact originalRadialCutoff_one hρ (by rwa [abs_of_nonneg hs])
  · intro s hs
    exact originalRadialCutoff_zero hρ (by linarith)

/-- Compact admissible configurations supply a single positive physical
radius and an actual cutoff at that radius, before choosing p or a center. -/
theorem compact_configuration_original_cutoff {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ Matching.admissibleConfigurations N Ω) :
    ∃ ρ : ℝ,0 < ρ ∧
      (∀ ξ∈K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω) ∧
      (∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ∃ χ : ℝ → ℝ,ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
        (∀ s,χ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s,|χ s| ≤ 1) ∧
        (∀ s,0 ≤ s → s ≤ ρ → χ s = 1) ∧
        (∀ᶠ s in 𝓝 (0 : ℝ),χ s = 1) ∧
        (∀ s,2*ρ ≤ s → χ s = 0) ∧ (∀ s,3*ρ ≤ s → χ s = 0) := by
  obtain ⟨ρ,hρ,hi,hs⟩ := Geometric.compact_configuration_radius hΩ hK hsub
  exact ⟨ρ,hρ,hi,hs,exists_original_radial_cutoff hρ⟩

end RadialPower.LinearInverse
