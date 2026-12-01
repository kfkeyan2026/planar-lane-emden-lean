import PaperIdentificationSingularMomentAlgebra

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

theorem QuantizedFiniteCores.actual_singular_core_moments {D:Domain}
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
      let sol:=sameCenterRadial Z (ξ a) hp hq n
      let L:=Real.log (1/peakScale Z (ξ a) n)
      |(q n/peakA Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),
          (-(Real.log ‖ξ a n-z‖)/(2*Real.pi))*((Z n).v z)^(p n))-
        (massA sol*L-tailC sol+peakNormalizedU Z (ξ a) n 0)|≤C*(1+|L|)*(peakScale Z (ξ a) n)^γ ∧
      |(p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),
          (-(Real.log ‖ξ a n-z‖)/(2*Real.pi))*((Z n).u z)^(q n))-
        (massB sol*L-tailD sol)|≤C*(1+|L|)*(peakScale Z (ξ a) n)^γ := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  obtain ⟨C,hC,hmom⟩:=Q.actual_source_moments hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  refine ⟨C/(2*Real.pi),by positivity,?_⟩
  filter_upwards [hmom,H.normalization a ha,(H.centers a ha).eventually (ball_mem_nhds _ hρ)]
    with n hmom hN hξ
  obtain ⟨hfu,hfv,hlu,hlv,hmu,hmv,hju,hjv⟩:=hmom
  have hlocal:ball (ξ a n) (2*r)⊆D.region:=by
    intro z hz
    apply hball a ha
    have ht:=dist_triangle z (ξ a n) (a:Plane)
    have h1:=mem_ball.mp hz
    have h2:=mem_ball.mp hξ
    exact mem_closedBall.mpr (by linarith)
  have heU:=normalized_core_self_log_integral (zero_lt_one.trans (hp n)) hN.2.2.1 hN.1 hN.2.1
    hN.2.2.2.1 (Z n).v (ξ a n) (fun z hz=>((Z n).positive_v z (hlocal hz)).le) hfu hlu
  have heV:=normalized_core_self_log_integral (zero_lt_one.trans (hq n)) hN.2.2.1 hN.2.1 hN.1
    hN.2.2.2.2.1 (Z n).u (ξ a n) (fun z hz=>((Z n).positive_u z (hlocal hz)).le) hfv hlv
  constructor
  · have he:=singular_moment_coefficient_error (L:=Real.log (1/peakScale Z (ξ a) n)) hmu hju
    change _≤_ at he
    rw [heU]
    calc
      _ ≤ ((1+|Real.log (1/peakScale Z (ξ a) n)|)/(2*Real.pi))*(C*(peakScale Z (ξ a) n)^γ) := he
      _ = _ := by ring
  · have he:=singular_moment_coefficient_error (s:=0) (L:=Real.log (1/peakScale Z (ξ a) n)) hmv
      (by simpa only [sub_zero] using hjv)
    simp only [add_zero] at he
    rw [heV]
    calc
      _ ≤ ((1+|Real.log (1/peakScale Z (ξ a) n)|)/(2*Real.pi))*(C*(peakScale Z (ξ a) n)^γ) := he
      _ = _ := by ring

end PlanarArxiv.Multicore
