import PaperIdentificationRadialIntegralSystem
import PaperIdentificationActualPhysical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

/-- The whole-plane comparison system is supplied by the actual PDE,
the actual peak, and the same finite radial IVP. All source integrability
and central derivative observations are consequences of these data. -/
theorem MulticoreEntry.actual_integral_system {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m l u:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hm:2 < m)
    (hmass:∀t∈Icc k₀ k₁,m<2*(1+t) ∧ m<2*(1+t⁻¹))
    {a:closure D.region} (ha:a∈F) (hρ:0<ρ)
    (hball:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ)
    (hbudget:∃M>0,∀ᶠn in atTop,
      (q n/peakA Z (ξ a) n)*(∫z in D.region,((Z n).v z)^(p n))≤M ∧
      (p n/peakB Z (ξ a) n)*(∫z in D.region,((Z n).u z)^(q n))≤M) :
    ∃C>0,∀ᶠn in atTop,∃h₁ h₂ w₁ w₂:Plane→ℝ,
      CenteredPhysicalError (peakScale Z (ξ a) n) C h₁ ∧
      CenteredPhysicalError (peakScale Z (ξ a) n) C h₂ ∧
      EqOn w₁ (fun z=>peakNormalizedU Z (ξ a) n z-(sameCenterRadial Z (ξ a) hp hq n).u ‖z‖)
        (ball 0 (2*r/peakScale Z (ξ a) n)) ∧
      EqOn w₂ (fun z=>peakNormalizedV Z (ξ a) n z-(sameCenterRadial Z (ξ a) hp hq n).v ‖z‖)
        (ball 0 (2*r/peakScale Z (ξ a) n)) ∧
      InLogPairSpace w₁ w₂ ∧ w₁ 0=0 ∧ w₂ 0=0 ∧ HasFDerivAt w₂ (0:Plane→L[ℝ]ℝ) 0 ∧
      (∀y,w₁ y=bridgePotential (fun z=>actualRadialCoefficientU Z (ξ a) hp hq (2*r) n z*w₂ z) y+h₁ y+
        bridgePotential (actualAnnularRadialSourceU Z (ξ a) hp hq r n) y) ∧
      (∀y,w₂ y=bridgePotential (fun z=>actualRadialCoefficientV Z (ξ a) hp hq (2*r) n z*w₁ z) y+h₂ y+
        bridgePotential (actualAnnularRadialSourceV Z (ξ a) hp hq r n) y) := by
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨C,hC,hphys⟩:=H.actual_physical_errors hp hq ha hρ hball hr hrρ hbudget
  obtain ⟨B,hB,hRb⟩:=actual_radial_source_decay hpt hp hq hJ hk₀ hm hratio
    (H.shooting_parameter_in_interval hκ hk hkI hJ ha) (sameCenterRadial Z (ξ a) hp hq)
  obtain ⟨A,_hA,hAb⟩:=H.tails m hm hmass
  refine ⟨C,hC,?_⟩
  filter_upwards [hphys,hRb,hAb,H.normalization a ha,
    H.normalized_fields_core_continuous ha hρ hball hrρ,
    (H.centers a ha).eventually (ball_mem_nhds (a:Plane) hρ)] with n hphys hRb hAb hN hcont hξ
  obtain ⟨h₁,h₂,hh₁,hh₂,heU,heV⟩:=hphys
  have hδ:=hN.2.2.1
  have hξD:ξ a n∈D.region:=hball (mem_closedBall.mpr (by
    have hh:=mem_ball.mp hξ
    linarith))
  have hVcd:ContDiffAt ℝ 2 (peakNormalizedV Z (ξ a) n) 0 := by
    have hbase:ContDiffAt ℝ 2 (Z n).v (ξ a n+peakScale Z (ξ a) n • (0:Plane)) := by
      simpa only [smul_zero,add_zero] using (Z n).smooth_v (ξ a n) hξD
    have hmap:ContDiffAt ℝ 2 (fun y:Plane=>ξ a n+peakScale Z (ξ a) n • y) 0:=by fun_prop
    exact contDiffAt_const.mul (((hbase.comp (0:Plane) hmap).div_const _).sub contDiffAt_const)
  have hVd:HasFDerivAt (peakNormalizedV Z (ξ a) n) (0:Plane→L[ℝ]ℝ) 0 := by
    have hh:=hVcd.differentiableAt (by norm_num) |>.hasFDerivAt
    rwa [hN.2.2.2.2.2.2] at hh
  have hactual:∀z∈ball (0:Plane) (4*r/peakScale Z (ξ a) n),
      powerSource (p n) (peakNormalizedV Z (ξ a) n z)+
        powerSource (q n) (peakNormalizedU Z (ξ a) n z)≤
          (2*Real.exp A)*(1+‖z‖)^(-m) := by
    intro z hz
    have hzρ:‖z‖≤ρ/peakScale Z (ξ a) n:=
      (mem_ball_zero_iff.mp hz).le.trans (div_le_div_of_nonneg_right hrρ hδ.le)
    have hu:=power_source_decay_of_log (by linarith [hq n] : 0<q n) (hAb a ha z hzρ).1
    have hv:=power_source_decay_of_log (by linarith [hp n] : 0<p n) (hAb a ha z hzρ).2.1
    rw [abs_of_nonneg (powerSource_nonneg _ _)] at hu hv
    linarith
  have hhb:∀y,|h₁ y|≤C*ell y ∧ |h₂ y|≤C*ell y := by
    intro y
    have hle:min (peakScale Z (ξ a) n*‖y‖) 1≤ell y:=(min_le_right _ _).trans (one_le_ell y)
    exact ⟨(hh₁.bound y).trans (mul_le_mul_of_nonneg_left hle hC.le),
      (hh₂.bound y).trans (mul_le_mul_of_nonneg_left hle hC.le)⟩
  have heU':∀y∈ball (0:Plane) (2*r/peakScale Z (ξ a) n),
      peakNormalizedU Z (ξ a) n y-peakNormalizedU Z (ξ a) n 0=
        bridgePotential ((ball (0:Plane) (4*r/peakScale Z (ξ a) n)).indicator
          (fun z=>powerSource (p n) (peakNormalizedV Z (ξ a) n z))) y+h₁ y:=
    fun y hy=>heU y (mem_ball_zero_iff.mp hy).le
  have heV':∀y∈ball (0:Plane) (2*r/peakScale Z (ξ a) n),
      peakNormalizedV Z (ξ a) n y=
        bridgePotential ((ball (0:Plane) (4*r/peakScale Z (ξ a) n)).indicator
          (fun z=>powerSource (q n) (peakNormalizedU Z (ξ a) n z))) y+h₂ y := by
    intro y hy
    simpa only [hN.2.2.2.2.2.1,sub_zero] using heV y (mem_ball_zero_iff.mp hy).le
  obtain ⟨w₁,w₂,hw⟩:=finite_radial_core_integral_system (sameCenterRadial Z (ξ a) hp hq n)
    (hp n) (hq n) hm (by positivity : 0<2*r/peakScale Z (ξ a) n)
    (div_le_div_of_nonneg_right (by linarith : 2*r≤4*r) hδ.le)
    (by positivity : 0≤2*Real.exp A) hB.le
    (peakNormalizedU Z (ξ a) n) (peakNormalizedV Z (ξ a) n) h₁ h₂ hcont.1 hcont.2
    rfl hN.2.2.2.2.2.1 hVd hh₁.continuous hh₂.continuous hhb hactual hRb heU' heV'
  exact ⟨h₁,h₂,w₁,w₂,hh₁,hh₂,hw⟩

end PlanarArxiv.Multicore
