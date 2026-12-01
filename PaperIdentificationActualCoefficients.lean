import PaperIdentificationCoefficientLimit
import PaperIdentificationRadialSlope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

def actualRadialCoefficientU {D:Domain} {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n))
    (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (r:ℝ) (n:ℕ) : Plane→ℝ :=
  truncatedMeanSlope (p n) (r/peakScale Z ξ n)
    (fun y=>(sameCenterRadial Z ξ hp hq n).v ‖y‖) (peakNormalizedV Z ξ n)

def actualRadialCoefficientV {D:Domain} {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n))
    (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (r:ℝ) (n:ℕ) : Plane→ℝ :=
  truncatedMeanSlope (q n) (r/peakScale Z ξ n)
    (fun y=>(sameCenterRadial Z ξ hp hq n).u ‖y‖) (peakNormalizedU Z ξ n)

theorem normalized_field_core_continuous {D:Domain} {w:Plane→ℝ}
    (hw:ContinuousOn w (closure D.region)) {δ t B r:ℝ} (hδ:0<δ)
    {x:Plane} (hb:closedBall x r⊆D.region) :
    ContinuousOn (fun y=>t*(w (x+δ • y)/B-1)) (closedBall (0:Plane) (r/δ)) := by
  have hm : MapsTo (fun y:Plane=>x+δ • y) (closedBall 0 (r/δ)) (closure D.region) := by
    intro y hy
    apply subset_closure (hb ?_)
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    have hy' : ‖y‖≤r/δ := by simpa only [mem_closedBall,dist_zero_right] using hy
    nlinarith [(le_div_iff₀ hδ).mp hy']
  exact ((((hw.comp (by fun_prop) hm).div_const B).sub continuousOn_const).const_mul t)

theorem MulticoreEntry.coefficients_integrable {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) {a:closure D.region} (ha:a∈F)
    (hρ:0<ρ) (hb:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:r≤ρ) :
    ∀ᶠn in atTop,Integrable (actualRadialCoefficientU Z (ξ a) hp hq r n) ∧
      Integrable (actualRadialCoefficientV Z (ξ a) hp hq r n) := by
  filter_upwards [H.normalization a ha,(H.centers a ha).eventually (ball_mem_nhds (a:Plane) hρ)] with n hn hc
  have hball : closedBall (ξ a n) r⊆D.region := by
    intro x hx
    apply hb
    have ht := dist_triangle x (ξ a n) (a:Plane)
    have hx' := mem_closedBall.mp hx
    have hc' := mem_ball.mp hc
    exact mem_closedBall.mpr (by linarith)
  have hδ := hn.2.2.1
  have hru : Continuous (fun y:Plane=>(sameCenterRadial Z (ξ a) hp hq n).u ‖y‖) :=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).equation_u.continuous.comp
      continuous_norm.continuousOn (fun y _=>norm_nonneg y))
  have hrv : Continuous (fun y:Plane=>(sameCenterRadial Z (ξ a) hp hq n).v ‖y‖) :=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).equation_v.continuous.comp
      continuous_norm.continuousOn (fun y _=>norm_nonneg y))
  exact ⟨truncatedMeanSlope_integrable (hp n) hrv.continuousOn
    (normalized_field_core_continuous (Z n).continuous_v hδ hball),
    truncatedMeanSlope_integrable (hq n) hru.continuousOn
      (normalized_field_core_continuous (Z n).continuous_u hδ hball)⟩

/-- Both coefficients are attached to the same true pair and the same
finite radial IVP; their products are exactly the two source errors. -/
theorem actualRadialCoefficients_source_identity {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (r:ℝ) (n:ℕ) : ∀y∈ball (0:Plane) (r/peakScale Z ξ n),
    actualRadialCoefficientU Z ξ hp hq r n y*
      (peakNormalizedV Z ξ n y-(sameCenterRadial Z ξ hp hq n).v ‖y‖) =
      powerSource (p n) (peakNormalizedV Z ξ n y)-powerSource (p n) ((sameCenterRadial Z ξ hp hq n).v ‖y‖) ∧
    actualRadialCoefficientV Z ξ hp hq r n y*
      (peakNormalizedU Z ξ n y-(sameCenterRadial Z ξ hp hq n).u ‖y‖) =
      powerSource (q n) (peakNormalizedU Z ξ n y)-powerSource (q n) ((sameCenterRadial Z ξ hp hq n).u ‖y‖) := by
  intro y hy
  exact ⟨truncatedMeanSlope_source_identity (hp n) _ _ y hy,
    truncatedMeanSlope_source_identity (hq n) _ _ y hy⟩

end PlanarArxiv.Multicore
