import PaperIdentificationSourceMoments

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

def actualCoreSourceU {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (r:ℝ) (n:ℕ) : Plane→ℝ :=
  (ball (0:Plane) (r/peakScale Z ξ n)).indicator
    (fun y=>powerSource (p n) (peakNormalizedV Z ξ n y))

def actualCoreSourceV {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (r:ℝ) (n:ℕ) : Plane→ℝ :=
  (ball (0:Plane) (r/peakScale Z ξ n)).indicator
    (fun y=>powerSource (q n) (peakNormalizedU Z ξ n y))

/-- The actual normalized source masses and logarithmic moments agree,
to the proved small error, with the coefficients of the finite radial IVP.
All four integrals refer to the same moving physical core. -/
theorem QuantizedFiniteCores.actual_source_moments {D:Domain}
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
      let f:=actualCoreSourceU Z (ξ a) (2*r) n
      let g:=actualCoreSourceV Z (ξ a) (2*r) n
      let sol:=sameCenterRadial Z (ξ a) hp hq n
      Integrable f ∧ Integrable g ∧
      Integrable (fun z=>Real.log ‖z‖*f z) ∧ Integrable (fun z=>Real.log ‖z‖*g z) ∧
      |(∫z,f z)-2*Real.pi*massA sol|≤C*(peakScale Z (ξ a) n)^γ ∧
      |(∫z,g z)-2*Real.pi*massB sol|≤C*(peakScale Z (ξ a) n)^γ ∧
      |(∫z,Real.log ‖z‖*f z)-2*Real.pi*(tailC sol-peakNormalizedU Z (ξ a) n 0)|≤C*(peakScale Z (ξ a) n)^γ ∧
      |(∫z,Real.log ‖z‖*g z)-2*Real.pi*tailD sol|≤C*(peakScale Z (ξ a) n)^γ := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨C,hC,herr⟩:=Q.actual_source_error hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  refine ⟨C,hC,?_⟩
  filter_upwards [herr,H.shooting_parameter_in_interval hκ hk hkI hJ ha,hqt.eventually_gt_atTop (-l)]
    with n hn hs hnq
  have hs0:-q n<peakNormalizedU Z (ξ a) n 0:=by linarith [hs.1]
  have hi:=finite_radial_source_integrability (sameCenterRadial Z (ξ a) hp hq n)
    (zero_lt_one.trans (hp n)) (zero_lt_one.trans (hq n)) hs0
  have he:=finite_radial_source_integrals (sameCenterRadial Z (ξ a) hp hq n)
  have hu:=hn.1.integral_differences hi.1 hi.2.2.1
  have hv:=hn.2.integral_differences hi.2.1 hi.2.2.2
  change Integrable (actualCoreSourceU Z (ξ a) (2*r) n) ∧ _ at hu
  change Integrable (actualCoreSourceV Z (ξ a) (2*r) n) ∧ _ at hv
  refine ⟨hu.1,hv.1,hu.2.1,hv.2.1,?_,?_,?_,?_⟩
  · simpa only [actualCoreSourceU,he.1] using hu.2.2.1
  · simpa only [actualCoreSourceV,he.2.1] using hv.2.2.1
  · simpa only [actualCoreSourceU,he.2.2.1] using hu.2.2.2
  · simpa only [actualCoreSourceV,he.2.2.2] using hv.2.2.2

end PlanarArxiv.Multicore
