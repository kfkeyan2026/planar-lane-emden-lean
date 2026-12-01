import PaperIdentificationEnergyRadialError
import PaperIdentificationSourceErrorNorm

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

def LogSourceErrorBound (γ δ C:ℝ) (f:Plane→ℝ) : Prop :=
  Integrable f ∧ Integrable (fun z=>(1+|Real.log ‖z‖|)*|f z|) ∧
    (∀z,|f z|≤C*δ^γ) ∧ (∫z,(1+|Real.log ‖z‖|)*|f z|)≤C*δ^γ

def actualCoreSourceErrorU {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (r:ℝ) (n:ℕ) : Plane→ℝ :=
  fun z=>(ball (0:Plane) (r/peakScale Z ξ n)).indicator
    (fun y=>powerSource (p n) (peakNormalizedV Z ξ n y)) z-
      powerSource (p n) ((sameCenterRadial Z ξ hp hq n).v ‖z‖)

def actualCoreSourceErrorV {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (r:ℝ) (n:ℕ) : Plane→ℝ :=
  fun z=>(ball (0:Plane) (r/peakScale Z ξ n)).indicator
    (fun y=>powerSource (q n) (peakNormalizedU Z ξ n y)) z-
      powerSource (q n) ((sameCenterRadial Z ξ hp hq n).u ‖z‖)

/-- The two true ordinary sources on the same physical core approximate
the entire finite radial sources in supremum and absolute logarithmic
moment norms. This follows from original finite-energy extraction, without
an assumed source error or assumed matching parameters. -/
theorem QuantizedFiniteCores.actual_source_error {D:Domain}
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
      LogSourceErrorBound γ (peakScale Z (ξ a) n) C (actualCoreSourceErrorU Z (ξ a) hp hq (2*r) n) ∧
      LogSourceErrorBound γ (peakScale Z (ξ a) n) C (actualCoreSourceErrorV Z (ξ a) hp hq (2*r) n) := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hm2:2 < m:=by linarith
  have h2r:2*r≤ρ:=by linarith
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨B,hB,E,hE,herr⟩:=Q.centered_radial_error hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  obtain ⟨Cc,hCc,hcoef⟩:=H.actual_coefficient_decay hp hq hpt hqt hk₀ hratio hκ hJ hm2 hmm hmass ha h2r
  obtain ⟨Br,hBr,hrad⟩:=actual_radial_source_decay hpt hp hq hJ hk₀ hm2 hratio
    (H.shooting_parameter_in_interval hκ hk hkI hJ ha) (sameCenterRadial Z (ξ a) hp hq)
  obtain ⟨K,hK,hnorm⟩:=core_source_error_norm hγ hγ1 hm (by positivity : 0<2*r)
  let C:=K*(Cc*(E+B)+Br*(2*r)^(-γ))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [herr,hcoef,hrad,H.normalization a ha,
    H.normalized_fields_core_continuous ha hρ (hball a ha) h2r] with n herr hcoef hrad hN hcont
  obtain ⟨h₁,h₂,hh₁,hh₂,herr⟩:=herr
  have hδ:=hN.2.2.1
  have hruc:Continuous (fun z:Plane=>(sameCenterRadial Z (ξ a) hp hq n).u ‖z‖):=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).equation_u.continuous.comp
      continuous_norm.continuousOn (fun z _=>norm_nonneg z))
  have hrvc:Continuous (fun z:Plane=>(sameCenterRadial Z (ξ a) hp hq n).v ‖z‖):=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).equation_v.continuous.comp
      continuous_norm.continuousOn (fun z _=>norm_nonneg z))
  constructor
  · exact hnorm (p n) (peakScale Z (ξ a) n) Cc E B Br (hp n) hδ hCc.le hE.le hB.le hBr.le
      (fun z=>(sameCenterRadial Z (ξ a) hp hq n).v ‖z‖) (peakNormalizedV Z (ξ a) n) h₂
      hrvc hcont.2 (fun z=>(hcoef z).2.2.1) hh₂.bound
      (fun z hz=>(le_add_of_nonneg_left (abs_nonneg _)).trans (herr z hz))
      (fun z=>by
        rw [abs_of_nonneg (powerSource_nonneg _ _)]
        exact (le_add_of_nonneg_right (powerSource_nonneg _ _)).trans (hrad ‖z‖ (norm_nonneg z)))
  · exact hnorm (q n) (peakScale Z (ξ a) n) Cc E B Br (hq n) hδ hCc.le hE.le hB.le hBr.le
      (fun z=>(sameCenterRadial Z (ξ a) hp hq n).u ‖z‖) (peakNormalizedU Z (ξ a) n) h₁
      hruc hcont.1 (fun z=>(hcoef z).2.2.2) hh₁.bound
      (fun z hz=>(le_add_of_nonneg_right (abs_nonneg _)).trans (herr z hz))
      (fun z=>by
        rw [abs_of_nonneg (powerSource_nonneg _ _)]
        exact (le_add_of_nonneg_left (powerSource_nonneg _ _)).trans (hrad ‖z‖ (norm_nonneg z)))

end PlanarArxiv.Multicore
