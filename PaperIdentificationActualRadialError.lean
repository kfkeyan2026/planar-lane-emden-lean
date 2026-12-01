import PaperIdentificationActualIntegralSystem
import PaperIdentificationActualInverse
import PaperIdentificationSubtractedEstimate
import PaperIdentificationAnnularRegular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

/-- The actual radial error after removing the physical regular field is
small in the logarithmic norm. All hypotheses of the inverse theorem,
all forcing bounds and the whole-plane extension have been supplied from
the actual entry data and its true total-source budget. -/
theorem MulticoreEntry.actual_centered_radial_error {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    {a:closure D.region} (ha:a∈F) (hρ:0<ρ)
    (hball:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ)
    (hbudget:∃M>0,∀ᶠn in atTop,
      (q n/peakA Z (ξ a) n)*(∫z in D.region,((Z n).v z)^(p n))≤M ∧
      (p n/peakB Z (ξ a) n)*(∫z in D.region,((Z n).u z)^(q n))≤M) :
    ∃B>0,∃E>0,∀ᶠn in atTop,∃h₁ h₂:Plane→ℝ,
      CenteredPhysicalError (peakScale Z (ξ a) n) B h₁ ∧
      CenteredPhysicalError (peakScale Z (ξ a) n) B h₂ ∧
      ∀y∈ball (0:Plane) (2*r/peakScale Z (ξ a) n),
        |peakNormalizedU Z (ξ a) n y-(sameCenterRadial Z (ξ a) hp hq n).u ‖y‖-h₁ y|+
        |peakNormalizedV Z (ξ a) n y-(sameCenterRadial Z (ξ a) hp hq n).v ‖y‖-h₂ y|≤
          E*(peakScale Z (ξ a) n)^γ*ell y := by
  have hm2:2 < m:=by linarith
  have hmassm:∀t∈Icc k₀ k₁,m<2*(1+t) ∧ m<2*(1+t⁻¹):=
    fun t ht=>⟨hmm.trans (hmass t ht).1,hmm.trans (hmass t ht).2⟩
  have h2r:2*r≤ρ:=by linarith
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨B,hB,hsys⟩:=H.actual_integral_system hp hq hpt hk₀ hratio hκ hJ hm2 hmassm ha hρ hball hr hrρ hbudget
  obtain ⟨T,hT,htail⟩:=H.actual_annular_tail_small hp hq hpt hk₀ hratio hκ hJ hγ hm hmassm ha hρ hball hr hrρ
  obtain ⟨C,hC,hdec⟩:=H.actual_coefficient_decay hp hq hpt hqt hk₀ hratio hκ hJ hm2 hmm hmass ha h2r
  obtain ⟨D₁,hD,hInv⟩:=H.actual_logarithmic_inverse hp hq hpt hqt hk₀ hratio hκ hJ hm2 hmm hmass ha hρ hball
    (by positivity : 0<2*r) h2r
  obtain ⟨K,hK,hEstimate⟩:=subtracted_logarithmic_estimate hγ hγ1 hm
  obtain ⟨Br,hBr,hR⟩:=actual_radial_source_decay hpt hp hq hJ hk₀ hm2 hratio
    (H.shooting_parameter_in_interval hκ hk hkI hJ ha) (sameCenterRadial Z (ξ a) hp hq)
  let E:=D₁*(3*(K*C*B+T)+B)
  refine ⟨B,hB,E,by dsimp [E]; positivity,?_⟩
  filter_upwards [hsys,htail,hdec,hInv,hR,H.normalization a ha,
    H.coefficients_measurable hp hq ha hρ hball h2r,
    H.normalized_fields_core_continuous ha hρ hball hrρ,
    (H.scales a ha).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with
      n hsys htail hdec hInv hR hN hcm hcont hδ1
  obtain ⟨h₁,h₂,w₁,w₂,hh₁,hh₂,hew₁,hew₂,hw,hw₁0,hw₂0,hw₂d,he₁,he₂⟩:=hsys
  have hδ:=hN.2.2.1
  have hru:Continuous (fun z:Plane=>powerSource (p n) ((sameCenterRadial Z (ξ a) hp hq n).v ‖z‖)):=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).negative_equation_u.continuous_source.comp
      continuous_norm.continuousOn (fun z _=>norm_nonneg z))
  have hrv:Continuous (fun z:Plane=>powerSource (q n) ((sameCenterRadial Z (ξ a) hp hq n).u ‖z‖)):=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).negative_equation_v.continuous_source.comp
      continuous_norm.continuousOn (fun z _=>norm_nonneg z))
  have hrub (z:Plane):|powerSource (p n) ((sameCenterRadial Z (ξ a) hp hq n).v ‖z‖)|≤Br := by
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    exact ((le_add_of_nonneg_right (powerSource_nonneg _ _)).trans (hR ‖z‖ (norm_nonneg z))).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith : -m≤0)) hBr.le)
  have hrvb (z:Plane):|powerSource (q n) ((sameCenterRadial Z (ξ a) hp hq n).u ‖z‖)|≤Br := by
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    exact ((le_add_of_nonneg_left (powerSource_nonneg _ _)).trans (hR ‖z‖ (norm_nonneg z))).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith : -m≤0)) hBr.le)
  have hτ₁:=annular_difference_potential_regular
    ((powerSource_continuous (by linarith [hp n] : 0<p n)).comp_continuousOn hcont.2)
    hru hBr.le hrub htail.1
  have hτ₂:=annular_difference_potential_regular
    ((powerSource_continuous (by linarith [hq n] : 0<q n)).comp_continuousOn hcont.1)
    hrv hBr.le hrvb htail.2
  have hest:=hEstimate D₁ C B T (peakScale Z (ξ a) n) hD.le hC.le hB.le hT.le hδ hδ1.le
    (actualRadialCoefficientU Z (ξ a) hp hq (2*r) n) (actualRadialCoefficientV Z (ξ a) hp hq (2*r) n)
    w₁ w₂ h₁ h₂ (actualAnnularRadialSourceU Z (ξ a) hp hq r n) (actualAnnularRadialSourceV Z (ξ a) hp hq r n)
    hcm.1.aestronglyMeasurable hcm.2.aestronglyMeasurable
    (fun z=>(hdec z).2.2.1) (fun z=>(hdec z).2.2.2)
    hw hw₁0 hw₂0 hw₂d hh₁ hh₂ htail.1 htail.2 hτ₁.1 hτ₂.1 hτ₁.2 hτ₂.2 he₁ he₂ hInv
  have hfb:∀y,|w₁ y-h₁ y|+|w₂ y-h₂ y|≤(logPairNorm w₁ w₂+2*B)*ell y := by
    intro y
    have h1:(|h₁ y|)≤B*ell y:=(hh₁.bound y).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (one_le_ell y)) hB.le)
    have h2:(|h₂ y|)≤B*ell y:=(hh₂.bound y).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (one_le_ell y)) hB.le)
    nlinarith [abs_sub (w₁ y) (h₁ y),abs_sub (w₂ y) (h₂ y),hw.point_bound y]
  have hfspace:=(inLogPairSpace_of_point_bound (hw.continuous_left.sub hh₁.continuous)
    (hw.continuous_right.sub hh₂.continuous) hfb).1
  refine ⟨h₁,h₂,hh₁,hh₂,?_⟩
  intro y hy
  have hpoint:=(hfspace.point_bound y).trans (mul_le_mul_of_nonneg_right hest
    (zero_le_one.trans (one_le_ell y)))
  change |w₁ y-h₁ y|+|w₂ y-h₂ y|≤_ at hpoint
  rw [hew₁ hy,hew₂ hy] at hpoint
  exact hpoint

end PlanarArxiv.Multicore
