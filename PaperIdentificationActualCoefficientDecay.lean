import PaperIdentificationActualCoefficientLimits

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

/-- Both true comparison coefficients have one global power majorant.
Only the already proved actual entry and finite radial IVP estimates are
used: no radial-approximation error is required at this stage. -/
theorem MulticoreEntry.actual_coefficient_decay {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m m₀ l u:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hm:2 < m) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    {a:closure D.region} (ha:a∈F) {r:ℝ} (hr:r≤ρ) :
    ∃C>0,∀ᶠn in atTop,∀y:Plane,
      0≤actualRadialCoefficientU Z (ξ a) hp hq r n y ∧
      0≤actualRadialCoefficientV Z (ξ a) hp hq r n y ∧
      |actualRadialCoefficientU Z (ξ a) hp hq r n y|≤C*(1+‖y‖)^(-m) ∧
      |actualRadialCoefficientV Z (ξ a) hp hq r n y|≤C*(1+‖y‖)^(-m) := by
  have hkI : κ∈Icc k₀ k₁ := isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk : 0<κ := hk₀.trans_le hkI.1
  have hs := H.shooting_parameter_in_interval hκ hk hkI hJ ha
  obtain ⟨B,hB,hb⟩ := actual_radial_slope_decay hpt hp hq hJ hk₀ hm hratio hs
    (sameCenterRadial Z (ξ a) hp hq)
  obtain ⟨A,hA,ht⟩ := H.tails m₀ (by linarith) hmass
  have haU : ∀ᶠn in atTop,∀y∈ball (0:Plane) (r/peakScale Z (ξ a) n),
      peakNormalizedU Z (ξ a) n y≤A-m₀*Real.log (1+‖y‖) := by
    filter_upwards [ht,H.normalization a ha] with n hn hd y hy
    have hy' : ‖y‖≤ρ/peakScale Z (ξ a) n :=
      (show ‖y‖<r/peakScale Z (ξ a) n by simpa only [mem_ball,dist_zero_right] using hy).le.trans
        (div_le_div_of_nonneg_right hr hd.2.2.1.le)
    exact (hn a ha y hy').1
  have haV : ∀ᶠn in atTop,∀y∈ball (0:Plane) (r/peakScale Z (ξ a) n),
      peakNormalizedV Z (ξ a) n y≤A-m₀*Real.log (1+‖y‖) := by
    filter_upwards [ht,H.normalization a ha] with n hn hd y hy
    have hy' : ‖y‖≤ρ/peakScale Z (ξ a) n :=
      (show ‖y‖<r/peakScale Z (ξ a) n by simpa only [mem_ball,dist_zero_right] using hy).le.trans
        (div_le_div_of_nonneg_right hr hd.2.2.1.le)
    exact (hn a ha y hy').2.1
  have hbV : ∀ᶠn in atTop,∀y∈ball (0:Plane) (r/peakScale Z (ξ a) n),
      (max (1+(sameCenterRadial Z (ξ a) hp hq n).v ‖y‖/p n) 0)^(p n-1)≤B*(1+‖y‖)^(-m) := by
    filter_upwards [hb] with n hn y _hy
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hn y))
  have hbU : ∀ᶠn in atTop,∀y∈ball (0:Plane) (r/peakScale Z (ξ a) n),
      (max (1+(sameCenterRadial Z (ξ a) hp hq n).u ‖y‖/q n) 0)^(q n-1)≤B*(1+‖y‖)^(-m) := by
    filter_upwards [hb] with n hn y _hy
    exact (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hn y))
  obtain ⟨C₁,hC₁,h1⟩ := truncatedMeanSlope_uniform_decay hpt hmm hA.le hB.le haV hbV
  obtain ⟨C₂,hC₂,h2⟩ := truncatedMeanSlope_uniform_decay hqt hmm hA.le hB.le haU hbU
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [h1,h2] with n h1 h2 y
  have hw : 0≤(1+‖y‖)^(-m) := Real.rpow_nonneg (by positivity) _
  exact ⟨(h1 y).1,(h2 y).1,(h1 y).2.trans
    (mul_le_mul_of_nonneg_right (by linarith) hw),
    (h2 y).2.trans (mul_le_mul_of_nonneg_right (by linarith) hw)⟩

end PlanarArxiv.Multicore
