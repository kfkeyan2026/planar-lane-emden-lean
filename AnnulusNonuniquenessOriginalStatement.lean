import AnnulusNonuniquenessSelectedCompetitors

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.AnnulusNonuniqueness
open LeastEnergy CommonConcentration

/-- Complete original annulus nonuniqueness statement. The original real
exponent paths have no ordering or ratio restriction. The same subsequence
and interior point are chosen before the arbitrary positive error sequence.
All distances below are the sum of the two original uniform norms. -/
theorem original_annulus_concentration_nonuniqueness {a b : ℝ}
    (ha : 0<a) (hab : a<b) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution (annulusDomain a b ha hab) (p n) (q n))
    (hZ : ∀n,IsLeastEnergy (Z n)) :
    (∀ᶠn in atTop,
      (range (fun θ=>closedPair (rotated (annulus_rotation a b) (Z n) θ))).Infinite ∧
      (∀θ : ℝ,IsLeastEnergy (rotated (annulus_rotation a b) (Z n) θ)) ∧
      ∀θ ε : ℝ,0<ε → ∃W : Solution (annulusDomain a b ha hab) (p n) (q n),
        IsLeastEnergy W ∧ closedPair W≠closedPair (rotated (annulus_rotation a b) (Z n) θ) ∧
        solutionSumDistance W (rotated (annulus_rotation a b) (Z n) θ)<ε) ∧
    (∃j : ℕ→ℕ,StrictMono j ∧ ∃hp : ∀n,2≤p (j n), ∃hq : ∀n,2≤q (j n),
      ∃ξ : closure (annulus a b),(ξ:Plane)∈annulus a b ∧
      CommonEnergyConcentrates (fun n=>Z (j n)) hp hq ξ ∧
      ∀ε : ℕ→ℝ,(∀n,0<ε n) →
        ∃W : ∀n,Solution (annulusDomain a b ha hab) (p (j n)) (q (j n)),
          (∀n,IsLeastEnergy (W n) ∧ closedPair (W n)≠closedPair (Z (j n)) ∧
            solutionSumDistance (W n) (Z (j n))<ε n) ∧
          NormalizedEnergyConcentrates W hp hq ξ) := by
  exact ⟨actual_annulus_eventual_nonuniqueness ha hab p q hpt hqt Z hZ,
    actual_annulus_close_concentrating_subsequence ha hab p q hpt hqt Z hZ⟩

end PlanarPDE.AnnulusNonuniqueness
