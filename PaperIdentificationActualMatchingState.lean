import PaperIdentificationRadialCoefficientBounds
import MatchingSystem

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
open RadialPower.Matching RadialPower.ProjectionCell
local notation "Plane" => PlanarPDE.Plane

def actualMatchingState {D:Domain} {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n))
    (ξ:ℕ→Plane) (n:ℕ) : ℝ×ℝ :=
  (Real.log (1/peakScale Z ξ n)-p n*concentrationRate (q n/p n),
    p n*(peakNormalizedU Z ξ n 0-massRatioParameter globalSolution (q n/p n)))

theorem actual_matching_scale_identity {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (n:ℕ) :
    p n*concentrationRate (q n/p n)+(actualMatchingState Z ξ n).1=
      Real.log (1/peakScale Z ξ n) := by
  dsimp only [actualMatchingState]
  ring

theorem actual_matching_coefficient_identity {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (n:ℕ) :
    shiftedCoefficient (p n) (q n/p n) (actualMatchingState Z ξ n).2=
      ((massA (sameCenterRadial Z ξ hp hq n),massB (sameCenterRadial Z ξ hp hq n)),
        (tailC (sameCenterRadial Z ξ hp hq n),tailD (sameCenterRadial Z ξ hp hq n))) := by
  have hs:massRatioParameter globalSolution (q n/p n)+(actualMatchingState Z ξ n).2/p n=
      peakNormalizedU Z ξ n 0:=by
    dsimp only [actualMatchingState]
    field_simp [(zero_lt_one.trans (hp n)).ne']
    ring
  unfold shiftedCoefficient
  rw [hs]
  exact sameCenterRadial_coefficient_identity Z ξ hp hq n

theorem MulticoreEntry.actual_matching_amplitudes {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) {a:closure D.region} (ha:a∈F) :
    ∀ᶠn in atTop,
      amplitudeU (p n) ((q n/p n)*p n)
        (p n*concentrationRate (q n/p n)+(actualMatchingState Z (ξ a) n).1)=peakA Z (ξ a) n ∧
      amplitudeV (p n) ((q n/p n)*p n)
        (p n*concentrationRate (q n/p n)+(actualMatchingState Z (ξ a) n).1)=peakB Z (ξ a) n := by
  filter_upwards [H.normalization a ha] with n hn
  have hδ:Real.exp (-Real.log (1/peakScale Z (ξ a) n))=peakScale Z (ξ a) n:=by
    rw [one_div,Real.log_inv,neg_neg,Real.exp_log hn.2.2.1]
  have hA:=actual_amplitude_uniqueness (hp n) (hq n) hn.1 hn.2.1
    (L:=Real.log (1/peakScale Z (ξ a) n))
    (by rw [hδ]; exact hn.2.2.2.1) (by rw [hδ]; exact hn.2.2.2.2.1)
  rw [actual_matching_scale_identity,div_mul_cancel₀ _ (zero_lt_one.trans (hp n)).ne']
  exact ⟨hA.1.symm,hA.2.symm⟩

end PlanarArxiv.Multicore
