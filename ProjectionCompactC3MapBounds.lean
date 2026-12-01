import ProjectionCompactPullbackJets
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed genuine C3 map has uniformly bounded and Lipschitz first and
second actual derivatives on every compact set. No jet is supplied as data. -/
theorem compact_C3_map_jet_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ 3 g) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ,1 ≤ C ∧
      (∀ x ∈ K,‖fderiv ℝ g x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ C) ∧
      (∀ x ∈ K,∀ y ∈ K,‖g x-g y‖ ≤ C*dist x y) ∧
      (∀ x ∈ K,∀ y ∈ K,‖fderiv ℝ g x-fderiv ℝ g y‖ ≤ C*dist x y) ∧
      (∀ x ∈ K,∀ y ∈ K,‖iteratedFDeriv ℝ 2 g x-iteratedFDeriv ℝ 2 g y‖ ≤ C*dist x y) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hd2 : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 g) := hg.iteratedFDeriv_right (by norm_num)
  obtain ⟨L0,hL0⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hg1.locallyLipschitz.locallyLipschitzOn
  obtain ⟨L1,hL1⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hd1.locallyLipschitz.locallyLipschitzOn
  obtain ⟨L2,hL2⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hd2.locallyLipschitz.locallyLipschitzOn
  obtain ⟨A,hA,hAb⟩ := contDiff_compact_jets_bound 3 hg hK
  let C : ℝ := A+L0+L1+L2
  have h0 : (0 : ℝ) ≤ L0 := L0.coe_nonneg
  have h1 : (0 : ℝ) ≤ L1 := L1.coe_nonneg
  have h2 : (0 : ℝ) ≤ L2 := L2.coe_nonneg
  have hAC : A ≤ C := by dsimp [C]; linarith
  have h0C : (L0 : ℝ) ≤ C := by dsimp [C]; linarith
  have h1C : (L1 : ℝ) ≤ C := by dsimp [C]; linarith
  have h2C : (L2 : ℝ) ≤ C := by dsimp [C]; linarith
  refine ⟨C,hA.trans hAC,?_,?_,?_,?_⟩
  · intro x hx
    constructor
    · have h := hAb x hx 1 (by omega)
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans hAC
    · exact (hAb x hx 2 (by omega)).trans hAC
  · intro x hx y hy
    have h : ‖g x-g y‖ ≤ (L0 : ℝ)*dist x y := by simpa only [dist_eq_norm] using hL0.dist_le_mul x hx y hy
    exact h.trans
      (mul_le_mul_of_nonneg_right h0C dist_nonneg)
  · intro x hx y hy
    have h : ‖fderiv ℝ g x-fderiv ℝ g y‖ ≤ (L1 : ℝ)*dist x y := by simpa only [dist_eq_norm] using hL1.dist_le_mul x hx y hy
    exact h.trans
      (mul_le_mul_of_nonneg_right h1C dist_nonneg)
  · intro x hx y hy
    have h : ‖iteratedFDeriv ℝ 2 g x-iteratedFDeriv ℝ 2 g y‖ ≤ (L2 : ℝ)*dist x y := by simpa only [dist_eq_norm] using hL2.dist_le_mul x hx y hy
    exact h.trans
      (mul_le_mul_of_nonneg_right h2C dist_nonneg)

end RadialPower.ProjectionBoundaryRegularity
