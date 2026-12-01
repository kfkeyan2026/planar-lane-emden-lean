import PaperIdentificationActualMatchingState
import PaperIdentificationFiniteEnumeration
import MatchingExchangeMatchingAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
open RadialPower.Matching RadialPower.ProjectionCell
local notation "Plane" => PlanarPDE.Plane

def actualCoefficientRowU {D:Domain}
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (F:Finset (closure D.region))
    (ξ:closure D.region→ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (n:ℕ) (a:closure D.region) : ℝ :=
  q n+tailC (sameCenterRadial Z (ξ a) hp hq n)-
    massA (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n)+
    2*Real.pi*massA (sameCenterRadial Z (ξ a) hp hq n)*Perron.robinValue D hg (ξ a n)-
    2*Real.pi*∑b∈F.erase a,(peakA Z (ξ b) n/peakA Z (ξ a) n)*
      massA (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n)

def actualCoefficientRowV {D:Domain}
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (F:Finset (closure D.region))
    (ξ:closure D.region→ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (n:ℕ) (a:closure D.region) : ℝ :=
  p n+tailD (sameCenterRadial Z (ξ a) hp hq n)-
    massB (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n)+
    2*Real.pi*massB (sameCenterRadial Z (ξ a) hp hq n)*Perron.robinValue D hg (ξ a n)-
    2*Real.pi*∑b∈F.erase a,(peakB Z (ξ b) n/peakB Z (ξ a) n)*
      massB (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n)

/-- Relabeling the actual finite core set gives precisely the existing
construction matching map, with the same amplitudes and finite profiles. -/
theorem MulticoreEntry.enumerated_matching_system {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (e:Fin F.card≃{a // a∈F}) :
    ∀ᶠn in atTop,∀i:Fin F.card,
      matchingSystem (p n) (q n/p n) (Perron.robinValue D hg) (Perron.green D hg)
        (fun j=>ξ (e j) n) (fun j=>actualMatchingState Z (ξ (e j)) n) i=
        (actualCoefficientRowU hg Z F ξ hp hq n (e i),actualCoefficientRowV hg Z F ξ hp hq n (e i)) := by
  classical
  have hall:∀a:{a // a∈F},∀ᶠn in atTop,
      amplitudeU (p n) ((q n/p n)*p n)
        (p n*concentrationRate (q n/p n)+(actualMatchingState Z (ξ a) n).1)=peakA Z (ξ a) n ∧
      amplitudeV (p n) ((q n/p n)*p n)
        (p n*concentrationRate (q n/p n)+(actualMatchingState Z (ξ a) n).1)=peakB Z (ξ a) n:=
    fun a=>H.actual_matching_amplitudes hp hq a.property
  filter_upwards [Filter.eventually_all.mpr hall] with n hn i
  have hAU (j:Fin F.card): amplitudeU (p n) (q n)
      (Real.log (1/peakScale Z (ξ (e j)) n))=peakA Z (ξ (e j)) n:=by
    simpa only [actual_matching_scale_identity,div_mul_cancel₀ _ (zero_lt_one.trans (hp n)).ne'] using (hn (e j)).1
  have hAV (j:Fin F.card): amplitudeV (p n) (q n)
      (Real.log (1/peakScale Z (ξ (e j)) n))=peakB Z (ξ (e j)) n:=by
    simpa only [actual_matching_scale_identity,div_mul_cancel₀ _ (zero_lt_one.trans (hp n)).ne'] using (hn (e j)).2
  have hL (j:Fin F.card):=actual_matching_scale_identity Z (ξ (e j)) n
  have hC (j:Fin F.card):=actual_matching_coefficient_identity Z (ξ (e j)) hp hq n
  dsimp only [matchingSystem]
  simp only [hAU,hAV,hL,hC,div_mul_cancel₀ _ (zero_lt_one.trans (hp n)).ne']
  apply Prod.ext
  · dsimp only [actualCoefficientRowU]
    rw [sum_erase_enumeration F e i (fun b=>
      (peakA Z (ξ b) n/peakA Z (ξ (e i)) n)*massA (sameCenterRadial Z (ξ b) hp hq n)*
        Perron.green D hg (ξ (e i) n) (ξ b n))]
  · dsimp only [actualCoefficientRowV]
    rw [sum_erase_enumeration F e i (fun b=>
      (peakB Z (ξ b) n/peakB Z (ξ (e i)) n)*massB (sameCenterRadial Z (ξ b) hp hq n)*
        Perron.green D hg (ξ (e i) n) (ξ b n))]

end PlanarArxiv.Multicore
