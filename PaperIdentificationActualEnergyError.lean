import PaperIdentificationEnergyRadialError
import PaperIdentificationEnergyErrorNorm
import PaperIdentificationActualCoreEnvelope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

def actualCoreEnergyErrorU {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (r:ℝ) (n:ℕ) : Plane→ℝ :=
  fun z=>(ball (0:Plane) (r/peakScale Z ξ n)).indicator
    (fun y=>normalizedEnergySource (q n) (peakNormalizedU Z ξ n y)) z-
      normalizedEnergySource (q n) ((sameCenterRadial Z ξ hp hq n).u ‖z‖)

def actualCoreEnergyErrorV {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (r:ℝ) (n:ℕ) : Plane→ℝ :=
  fun z=>(ball (0:Plane) (r/peakScale Z ξ n)).indicator
    (fun y=>normalizedEnergySource (p n) (peakNormalizedV Z ξ n y)) z-
      normalizedEnergySource (p n) ((sameCenterRadial Z ξ hp hq n).v ‖z‖)

/-- Actual normalized physical energies approximate the same finite radial
IVP on the same moving core. No energy remainder is an input. -/
theorem QuantizedFiniteCores.actual_energy_error {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {a:closure D.region} (ha:a∈Q.atoms.points) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃C>0,∀ᶠn in atTop,
      LogSourceErrorBound γ (peakScale Z (ξ a) n) C (actualCoreEnergyErrorU Z (ξ a) hp hq (2*r) n) ∧
      LogSourceErrorBound γ (peakScale Z (ξ a) n) C (actualCoreEnergyErrorV Z (ξ a) hp hq (2*r) n) := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hm2:2 < m:=by linarith
  have h2r:2*r≤ρ:=by linarith
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  have hmassm:∀t∈Icc k₀ k₁,m<2*(1+t) ∧ m<2*(1+t⁻¹):=
    fun t ht=>⟨hmm.trans (hmass t ht).1,hmm.trans (hmass t ht).2⟩
  obtain ⟨B,hB,E,hE,herr⟩:=Q.centered_radial_error hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  obtain ⟨Ca,hCa,hactual⟩:=H.actual_core_source_bounds hp₀ hq₀ hm2 hmassm ha hρ (hball a ha) h2r
  obtain ⟨Cr,hCr,hrad⟩:=actual_radial_source_decay hpt hp hq hJ hk₀ hm2 hratio
    (H.shooting_parameter_in_interval hκ hk hkI hJ ha) (sameCenterRadial Z (ξ a) hp hq)
  obtain ⟨K,hK,hnorm⟩:=core_energy_error_norm hγ hγ1 hm (by positivity : 0<2*r)
  let C:=Ca+Cr
  have hC:0<C:=by dsimp [C]; positivity
  let D:=K*(C*(2*E+2*B)+(1+C)*C*(2*r)^(-γ))
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [herr,hactual,hrad,H.normalization a ha,
    H.normalized_fields_core_continuous ha hρ (hball a ha) h2r] with n herr hactual hrad hN hcont
  obtain ⟨h₁,h₂,hh₁,hh₂,herr⟩:=herr
  have hδ:=hN.2.2.1
  have hW (z:Plane):0≤(1+‖z‖)^(-m):=Real.rpow_nonneg (by positivity) _
  have hW1 (z:Plane):(1+‖z‖)^(-m)≤1:=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith)
  have hru (z:Plane):powerSource (q n) ((sameCenterRadial Z (ξ a) hp hq n).u ‖z‖)≤C*(1+‖z‖)^(-m):=by
    have hh:=(le_add_of_nonneg_left (powerSource_nonneg (p n) _)).trans (hrad ‖z‖ (norm_nonneg z))
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hW z))
  have hrv (z:Plane):powerSource (p n) ((sameCenterRadial Z (ξ a) hp hq n).v ‖z‖)≤C*(1+‖z‖)^(-m):=by
    have hh:=(le_add_of_nonneg_right (powerSource_nonneg (q n) _)).trans (hrad ‖z‖ (norm_nonneg z))
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hW z))
  have hau (z:Plane) (hz:z∈ball (0:Plane) (2*r/peakScale Z (ξ a) n)):
      powerSource (q n) (peakNormalizedU Z (ξ a) n z)≤C*(1+‖z‖)^(-m):=by
    have hh:=(hactual.2.2 z).2
    dsimp only [actualCoreSourceV] at hh
    rw [indicator_of_mem hz,abs_of_nonneg (powerSource_nonneg _ _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hW z))
  have hav (z:Plane) (hz:z∈ball (0:Plane) (2*r/peakScale Z (ξ a) n)):
      powerSource (p n) (peakNormalizedV Z (ξ a) n z)≤C*(1+‖z‖)^(-m):=by
    have hh:=(hactual.2.2 z).1
    dsimp only [actualCoreSourceU] at hh
    rw [indicator_of_mem hz,abs_of_nonneg (powerSource_nonneg _ _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hW z))
  have hbaseu (z:Plane):max (1+(sameCenterRadial Z (ξ a) hp hq n).u ‖z‖/q n) 0≤1+C:=
    powerSource_controls_base (hq n).le hC.le _ ((hru z).trans (by simpa using mul_le_mul_of_nonneg_left (hW1 z) hC.le))
  have hbasev (z:Plane):max (1+(sameCenterRadial Z (ξ a) hp hq n).v ‖z‖/p n) 0≤1+C:=
    powerSource_controls_base (hp n).le hC.le _ ((hrv z).trans (by simpa using mul_le_mul_of_nonneg_left (hW1 z) hC.le))
  have hruc:Continuous (fun z:Plane=>(sameCenterRadial Z (ξ a) hp hq n).u ‖z‖):=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).equation_u.continuous.comp
      continuous_norm.continuousOn (fun z _=>norm_nonneg z))
  have hrvc:Continuous (fun z:Plane=>(sameCenterRadial Z (ξ a) hp hq n).v ‖z‖):=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).equation_v.continuous.comp
      continuous_norm.continuousOn (fun z _=>norm_nonneg z))
  constructor
  · exact hnorm (q n) (peakScale Z (ξ a) n) C E B (1+C) (hq n) hδ hC.le hE.le hB.le (by positivity)
      (fun z=>(sameCenterRadial Z (ξ a) hp hq n).u ‖z‖) (peakNormalizedU Z (ξ a) n) h₁
      hruc hcont.1 hru hau hbaseu hh₁.bound
      (fun z hz=>(le_add_of_nonneg_right (abs_nonneg _)).trans (herr z hz))
  · exact hnorm (p n) (peakScale Z (ξ a) n) C E B (1+C) (hp n) hδ hC.le hE.le hB.le (by positivity)
      (fun z=>(sameCenterRadial Z (ξ a) hp hq n).v ‖z‖) (peakNormalizedV Z (ξ a) n) h₂
      hrvc hcont.2 hrv hav hbasev hh₂.bound
      (fun z hz=>(le_add_of_nonneg_left (abs_nonneg _)).trans (herr z hz))

end PlanarArxiv.Multicore
