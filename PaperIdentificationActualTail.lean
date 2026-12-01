import PaperIdentificationAnnularSource
import PaperIdentificationSourceMeasurability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

def CenteredSourceEstimate (γ δ C:ℝ) (g:Plane→ℝ) : Prop :=
  Integrable g ∧ Integrable (fun z=>(1+|Real.log ‖z‖|)*|g z|) ∧
  (∫z,(1+|Real.log ‖z‖|)*|g z|) ≤ C*δ^γ ∧
  (∀y,|bridgePotential g y| ≤ C*δ^γ*ell y) ∧ ‖bridgeGradient g‖ ≤ C*δ^γ

def actualAnnularRadialSourceU {D:Domain} {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n))
    (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (r:ℝ) (n:ℕ) : Plane→ℝ :=
  annularTailDifference (2*r/peakScale Z ξ n) (4*r/peakScale Z ξ n)
    (fun y=>powerSource (p n) (peakNormalizedV Z ξ n y))
    (fun y=>powerSource (p n) ((sameCenterRadial Z ξ hp hq n).v ‖y‖))

def actualAnnularRadialSourceV {D:Domain} {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n))
    (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (r:ℝ) (n:ℕ) : Plane→ℝ :=
  annularTailDifference (2*r/peakScale Z ξ n) (4*r/peakScale Z ξ n)
    (fun y=>powerSource (q n) (peakNormalizedU Z ξ n y))
    (fun y=>powerSource (q n) ((sameCenterRadial Z ξ hp hq n).u ‖y‖))

theorem power_source_decay_of_log {p m C t:ℝ} (hp:0<p) {y:Plane}
    (ht:t ≤ C-m*Real.log (1+‖y‖)) :
    |powerSource p t| ≤ Real.exp C*(1+‖y‖)^(-m) := by
  rw [abs_of_nonneg (powerSource_nonneg _ _)]
  apply (powerSource_le_exp hp t).trans
  calc
    Real.exp t ≤ Real.exp (C-m*Real.log (1+‖y‖)) := Real.exp_le_exp.mpr ht
    _ = _ := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < (1:ℝ)+‖y‖),←Real.exp_add]
      congr 1
      ring

/-- Both tail sources are derived from the actual multicore solution and
the same finite radial IVP. No small tail or radial-approximation error is
an input: the fixed physical annulus and the radial exterior supply it. -/
theorem MulticoreEntry.actual_annular_tail_small {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m l u γ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0 ≤ γ) (hm:2 < m-γ)
    (hmass:∀t∈Icc k₀ k₁,m<2*(1+t) ∧ m<2*(1+t⁻¹))
    {a:closure D.region} (ha:a∈F) (hρ:0<ρ)
    (hball:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃C>0,∀ᶠn in atTop,
      CenteredSourceEstimate γ (peakScale Z (ξ a) n) C (actualAnnularRadialSourceU Z (ξ a) hp hq r n) ∧
      CenteredSourceEstimate γ (peakScale Z (ξ a) n) C (actualAnnularRadialSourceV Z (ξ a) hp hq r n) := by
  have hm2 : 2 < m := by linarith
  have hkI : κ∈Icc k₀ k₁ := isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk : 0<κ := hk₀.trans_le hkI.1
  obtain ⟨B,hB,hRb⟩ := actual_radial_source_decay hpt hp hq hJ hk₀ hm2 hratio
    (H.shooting_parameter_in_interval hκ hk hkI hJ ha) (sameCenterRadial Z (ξ a) hp hq)
  obtain ⟨A,_hA,hAb⟩ := H.tails m hm2 hmass
  obtain ⟨K,hK,hest⟩ := annular_radial_tail_potential_small hγ hm hr
  refine ⟨K*(Real.exp A+B),by positivity,?_⟩
  filter_upwards [hRb,hAb,H.normalization a ha,
    H.normalized_fields_core_continuous ha hρ hball hrρ,
    (H.scales a ha).eventually (gt_mem_nhds (show (0:ℝ)<2*r by positivity))] with n hRb hAb hN hcont hδr
  have hδ := hN.2.2.1
  have hsmall (y:Plane) (hy:y∈ball (0:Plane) (4*r/peakScale Z (ξ a) n)) :
      ‖y‖ ≤ ρ/peakScale Z (ξ a) n :=
    (mem_ball_zero_iff.mp hy).le.trans (div_le_div_of_nonneg_right hrρ hδ.le)
  have hu : AEStronglyMeasurable (fun y=>powerSource (p n) (peakNormalizedV Z (ξ a) n y))
      (volume.restrict (ball (0:Plane) (4*r/peakScale Z (ξ a) n))) :=
    (((powerSource_continuous (by linarith [hp n])).comp_continuousOn hcont.2).mono
      ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hv : AEStronglyMeasurable (fun y=>powerSource (q n) (peakNormalizedU Z (ξ a) n y))
      (volume.restrict (ball (0:Plane) (4*r/peakScale Z (ξ a) n))) :=
    (((powerSource_continuous (by linarith [hq n])).comp_continuousOn hcont.1).mono
      ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hru : Continuous (fun y:Plane=>powerSource (p n) ((sameCenterRadial Z (ξ a) hp hq n).v ‖y‖)) :=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).negative_equation_u.continuous_source.comp
      continuous_norm.continuousOn (fun y _=>norm_nonneg y))
  have hrv : Continuous (fun y:Plane=>powerSource (q n) ((sameCenterRadial Z (ξ a) hp hq n).u ‖y‖)) :=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).negative_equation_v.continuous_source.comp
      continuous_norm.continuousOn (fun y _=>norm_nonneg y))
  constructor
  · exact hest _ (Real.exp A) B hδ hδr.le (by positivity) hB.le _ _ hu hru.aestronglyMeasurable
      (fun y hy=>power_source_decay_of_log (by linarith [hp n]) (hAb a ha y (hsmall y hy)).2.1)
      (fun y=>by
        rw [abs_of_nonneg (powerSource_nonneg _ _)]
        exact (le_add_of_nonneg_right (powerSource_nonneg _ _)).trans (hRb ‖y‖ (norm_nonneg y)))
  · exact hest _ (Real.exp A) B hδ hδr.le (by positivity) hB.le _ _ hv hrv.aestronglyMeasurable
      (fun y hy=>power_source_decay_of_log (by linarith [hq n]) (hAb a ha y (hsmall y hy)).1)
      (fun y=>by
        rw [abs_of_nonneg (powerSource_nonneg _ _)]
        exact (le_add_of_nonneg_left (powerSource_nonneg _ _)).trans (hRb ‖y‖ (norm_nonneg y)))

end PlanarArxiv.Multicore
