import PaperIdentificationEventualInverse
import PaperIdentificationActualCoefficientDecay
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

/-- Lemma 5.14 for the actual same-center mean-slope coefficients. Every
coefficient hypothesis is supplied by the original multicore solution. -/
theorem MulticoreEntry.actual_logarithmic_inverse {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m m₀ l u:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hm:2 < m) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    {a:closure D.region} (ha:a∈F) (hρ:0<ρ)
    (hball:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:0<r) (hrρ:r≤ρ) :
    ∃D₁>0,∀ᶠn in atTop,∀u v h₁ h₂:Plane→ℝ,
      InLogPairSpace u v→InLogPairSpace h₁ h₂→
      DifferentiableAt ℝ v 0→DifferentiableAt ℝ h₂ 0→
      (∀y,u y=bridgePotential (fun z=>actualRadialCoefficientU Z (ξ a) hp hq r n z*v z) y+h₁ y)→
      (∀y,v y=bridgePotential (fun z=>actualRadialCoefficientV Z (ξ a) hp hq r n z*u z) y+h₂ y)→
      u 0=0→v 0=0→
      logPairNorm u v≤D₁*(logPairNorm h₁ h₂+‖gradient h₂ 0‖+‖gradient v 0‖) := by
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨C,_hC,hdec⟩:=H.actual_coefficient_decay hp hq hpt hqt hk₀ hratio hκ hJ hm hmm hmass ha hrρ
  have hcm:=H.coefficients_measurable hp hq ha hρ hball hrρ
  have hcl:=H.actual_coefficient_limits hp hq hpt hqt hκ hk ha hr
  have hc:∀ᶠn in atTop,Measurable (actualRadialCoefficientU Z (ξ a) hp hq r n) ∧
      Measurable (actualRadialCoefficientV Z (ξ a) hp hq r n) ∧
      (∀z,0≤actualRadialCoefficientU Z (ξ a) hp hq r n z ∧
        actualRadialCoefficientU Z (ξ a) hp hq r n z≤C*(1+‖z‖)^(-m)) ∧
      (∀z,0≤actualRadialCoefficientV Z (ξ a) hp hq r n z ∧
        actualRadialCoefficientV Z (ξ a) hp hq r n z≤C*(1+‖z‖)^(-m)) := by
    filter_upwards [hcm,hdec] with n hcm hdec
    exact ⟨hcm.1,hcm.2,fun z=>⟨(hdec z).1,(le_abs_self _).trans (hdec z).2.2.1⟩,
      fun z=>⟨(hdec z).2.1,(le_abs_self _).trans (hdec z).2.2.2⟩⟩
  have hl₁:LocalCoefficientLimit (actualRadialCoefficientU Z (ξ a) hp hq r)
      (radialCoefficientV (massRatioParameter globalSolution κ)) := by
    intro R η _hR hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hcl R).1 η hη] with n hn z hz
    have he:=hn z (show z∈closedBall (0:Plane) R by simpa only [mem_closedBall,dist_zero_right] using hz)
    simpa only [Real.dist_eq,abs_sub_comm,canonicalV,radialCoefficientV] using he.le
  have hl₂:LocalCoefficientLimit (actualRadialCoefficientV Z (ξ a) hp hq r)
      (radialCoefficientU (massRatioParameter globalSolution κ)) := by
    intro R η _hR hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hcl R).2 η hη] with n hn z hz
    have he:=hn z (show z∈closedBall (0:Plane) R by simpa only [mem_closedBall,dist_zero_right] using hz)
    simpa only [Real.dist_eq,abs_sub_comm,canonicalU,radialCoefficientU] using he.le
  exact eventual_logarithmic_inverse hk hm _ _ hc hl₁ hl₂

end PlanarArxiv.Multicore
