import PaperIdentificationActualMatchingState
import GeometricMatchedIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
open RadialPower.Matching RadialPower.Geometric RadialPower.ProjectionCell
local notation "Plane" => PlanarPDE.Plane

def actualRadialCellU {D:Domain} {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n))
    (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (n:ℕ) (x:Plane):ℝ:=
  (peakA Z ξ n/q n)*(q n+(sameCenterRadial Z ξ hp hq n).u ((peakScale Z ξ n)⁻¹*‖x-ξ n‖))

def actualRadialCellV {D:Domain} {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n))
    (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (n:ℕ) (x:Plane):ℝ:=
  (peakB Z ξ n/p n)*(p n+(sameCenterRadial Z ξ hp hq n).v ((peakScale Z ξ n)⁻¹*‖x-ξ n‖))

theorem actual_matching_shooting_identity {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (n:ℕ) :
    massRatioParameter globalSolution (q n/p n)+(actualMatchingState Z ξ n).2/p n=
      peakNormalizedU Z ξ n 0 := by
  dsimp only [actualMatchingState]
  field_simp [(zero_lt_one.trans (hp n)).ne']
  ring

theorem MulticoreEntry.actual_radial_cells_classical {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) {a:closure D.region} (ha:a∈F) :
    ∀ᶠn in atTop,ContDiff ℝ 2 (actualRadialCellU Z (ξ a) hp hq n) ∧
      ContDiff ℝ 2 (actualRadialCellV Z (ξ a) hp hq n) ∧
      ∀x,-Laplacian.laplacian (actualRadialCellU Z (ξ a) hp hq n) x=
        (max (actualRadialCellV Z (ξ a) hp hq n x) 0)^(p n) ∧
        -Laplacian.laplacian (actualRadialCellV Z (ξ a) hp hq n) x=
          (max (actualRadialCellU Z (ξ a) hp hq n x) 0)^(q n) := by
  filter_upwards [H.normalization a ha] with n hn
  exact actual_physical_cell_equations (sameCenterRadial Z (ξ a) hp hq n)
    (hp n) (hq n) hn.1 hn.2.1 hn.2.2.1 (ξ a n) hn.2.2.2.1 hn.2.2.2.2.1

/-- The finite radial objects obtained from the actual peak are literally
the construction cells at the actual matching state. -/
theorem MulticoreEntry.actual_matched_cells_identity {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) {N:ℕ} (e:Fin N→closure D.region)
    (he:∀i,e i∈F) :
    ∀ᶠn in atTop,∀i:Fin N,∀hqκ:1<(q n/p n)*p n,
      matchedCellU (p n) (q n/p n) (hp n) hqκ
        (fun j=>ξ (e j) n) (fun j=>actualMatchingState Z (ξ (e j)) n) i=
        actualRadialCellU Z (ξ (e i)) hp hq n ∧
      matchedCellV (p n) (q n/p n) (hp n) hqκ
        (fun j=>ξ (e j) n) (fun j=>actualMatchingState Z (ξ (e j)) n) i=
        actualRadialCellV Z (ξ (e i)) hp hq n := by
  have hn:∀i:Fin N,∀ᶠn in atTop,
      0<peakScale Z (ξ (e i)) n:=fun i=>(H.normalization (e i) (he i)).mono (fun _ hn=>hn.2.2.1)
  have hA:∀i:Fin N,∀ᶠn in atTop,
      amplitudeU (p n) ((q n/p n)*p n)
        (p n*concentrationRate (q n/p n)+(actualMatchingState Z (ξ (e i)) n).1)=peakA Z (ξ (e i)) n ∧
      amplitudeV (p n) ((q n/p n)*p n)
        (p n*concentrationRate (q n/p n)+(actualMatchingState Z (ξ (e i)) n).1)=peakB Z (ξ (e i)) n:=
    fun i=>H.actual_matching_amplitudes hp hq (he i)
  filter_upwards [Filter.eventually_all.mpr hn,Filter.eventually_all.mpr hA] with n hn hA i hqκ
  have hδ:Real.exp (-(p n*concentrationRate (q n/p n)+(actualMatchingState Z (ξ (e i)) n).1))=
      peakScale Z (ξ (e i)) n:=by
    rw [actual_matching_scale_identity,one_div,Real.log_inv,neg_neg,Real.exp_log (hn i)]
  have hqu:(q n/p n)*p n=q n:=div_mul_cancel₀ _ (zero_lt_one.trans (hp n)).ne'
  have hprof (t:ℝ) (ht:t=q n) (ht1:1<t):
      (globalPowerSolution (p n) t (peakNormalizedU Z (ξ (e i)) n 0) (hp n) ht1).u=
        (sameCenterRadial Z (ξ (e i)) hp hq n).u ∧
      (globalPowerSolution (p n) t (peakNormalizedU Z (ξ (e i)) n 0) (hp n) ht1).v=
        (sameCenterRadial Z (ξ (e i)) hp hq n).v:=by
    subst t
    exact ⟨rfl,rfl⟩
  have hPr:=hprof _ hqu hqκ
  constructor
  · funext x
    dsimp only [matchedCellU]
    rw [(hA i).1,hδ]
    unfold matchedProfile
    rw [actual_matching_shooting_identity Z (ξ (e i)) hp n,hPr.1,hqu]
    rfl
  · funext x
    dsimp only [matchedCellV]
    rw [(hA i).2,hδ]
    unfold matchedProfile
    rw [actual_matching_shooting_identity Z (ξ (e i)) hp n,hPr.2]
    rfl

end PlanarArxiv.Multicore
