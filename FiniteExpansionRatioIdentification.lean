import FiniteExpansionBranchIdentification
import FiniteExpansionBranchSourceVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem ratioBranch_matches_power_family (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ τ : ℝ,
      0 < ρ → ρ ≤ δ → |τ| ≤ δ →
      ∀ a : PowerSolution (1/ρ) (κ/ρ) (s+τ), ∀ r ≥ 0,
      weightedProfileReal ((family s).complexPotentialDataU hs)
        (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).1) r=a.u r-(family s).u r ∧
      weightedProfileReal ((family s).complexPotentialDataV hs)
        (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).2) r=a.v r-(family s).v r := by
  obtain ⟨δ,hδ,hmatch⟩ := squaredBranch_matches_power_family family hs
  refine ⟨min δ (κ*δ),lt_min hδ (mul_pos hκ hδ),?_⟩
  intro ρ τ hρ hρδ hτ a r hr
  have hq : 0 < κ/ρ := div_pos hκ hρ
  have hqδ : 1/(κ/ρ) ≤ δ := by
    rw [one_div_div]
    exact (div_le_iff₀ hκ).mpr (by simpa only [mul_comm] using hρδ.trans (min_le_right _ _))
  have hroot1 : Real.sqrt (1/(1/ρ))=Real.sqrt ρ := by simp
  have hroot2 : Real.sqrt (1/(κ/ρ))=Real.sqrt ρ/Real.sqrt κ := by
    rw [one_div_div,Real.sqrt_div hρ.le]
  have hh := hmatch (1/ρ) (κ/ρ) (s+τ) (one_div_pos.mpr hρ) hq
    (by simpa using hρδ.trans (min_le_left _ _)) hqδ
    (by simpa only [add_sub_cancel_left] using hτ.trans (min_le_left _ _)) a ⟨r,hr⟩
  rw [hroot1,hroot2,add_sub_cancel_left] at hh
  have hW := (globalLogWeight_pos (family s).sourceMajorant hr).ne'
  constructor
  · change globalLogWeight (family s).sourceMajorant r*
      (profileExtend (((family s).squaredBranch hs ((Real.sqrt ρ,Real.sqrt ρ/Real.sqrt κ),τ)).1) r).re=
        a.u r-(family s).u r
    rw [profileExtend_apply _ hr,hh.1,Complex.div_ofReal_re,Complex.ofReal_re]
    exact mul_div_cancel₀ _ hW
  · change globalLogWeight (family s).sourceMajorant r*
      (profileExtend (((family s).squaredBranch hs ((Real.sqrt ρ,Real.sqrt ρ/Real.sqrt κ),τ)).2) r).re=
        a.v r-(family s).v r
    rw [profileExtend_apply _ hr,hh.2,Complex.div_ofReal_re,Complex.ofReal_re]
    exact mul_div_cancel₀ _ hW

end RadialPower

#print axioms RadialPower.ratioBranch_matches_power_family
