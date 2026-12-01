import PaperIdentificationPhysicalMoments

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

theorem QuantizedFiniteCores.actual_physical_core_masses {D:Domain}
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
      |(q n/peakA Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),((Z n).v z)^(p n))-
        2*Real.pi*massA (sameCenterRadial Z (ξ a) hp hq n)|≤C*(peakScale Z (ξ a) n)^γ ∧
      |(p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),((Z n).u z)^(q n))-
        2*Real.pi*massB (sameCenterRadial Z (ξ a) hp hq n)|≤C*(peakScale Z (ξ a) n)^γ := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  obtain ⟨C,hC,hmom⟩:=Q.actual_source_moments hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  refine ⟨C,hC,?_⟩
  filter_upwards [hmom,H.normalization a ha,(H.centers a ha).eventually (ball_mem_nhds _ hρ)]
    with n hmom hN hξ
  have hlocal:ball (ξ a n) (2*r)⊆D.region:=by
    intro z hz
    apply hball a ha
    have ht:=dist_triangle z (ξ a n) (a:Plane)
    have h1:=mem_ball.mp hz
    have h2:=mem_ball.mp hξ
    exact mem_closedBall.mpr (by linarith)
  have heU:(q n/peakA Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),((Z n).v z)^(p n))=
      ∫y,actualCoreSourceU Z (ξ a) (2*r) n y:=by
    simpa only [one_mul,actualCoreSourceU,peakNormalizedV] using
      normalized_core_test_integral (zero_lt_one.trans (hp n)) hN.2.2.1 hN.1 hN.2.1
        hN.2.2.2.1 (Z n).v (ξ a n) (fun z hz=>((Z n).positive_v z (hlocal hz)).le) (fun _=>1)
  have heV:(p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),((Z n).u z)^(q n))=
      ∫y,actualCoreSourceV Z (ξ a) (2*r) n y:=by
    simpa only [one_mul,actualCoreSourceV,peakNormalizedU] using
      normalized_core_test_integral (zero_lt_one.trans (hq n)) hN.2.2.1 hN.2.1 hN.1
        hN.2.2.2.2.1 (Z n).u (ξ a n) (fun z hz=>((Z n).positive_u z (hlocal hz)).le) (fun _=>1)
  rw [heU,heV]
  exact ⟨hmom.2.2.2.2.1,hmom.2.2.2.2.2.1⟩

theorem test_mass_error {I θ M μ A B C ε:ℝ}
    (hI:|I-θ*M|≤A*ε) (hM:|M-μ|≤B*ε) (hθ:|θ|≤C) :
    |I-θ*μ|≤(A+C*B)*ε := by
  have he:I-θ*μ=(I-θ*M)+θ*(M-μ):=by ring
  rw [he]
  have hh:|θ*(M-μ)|≤C*(B*ε):=by
    rw [abs_mul]
    exact mul_le_mul hθ hM (abs_nonneg _) ((abs_nonneg _).trans hθ)
  have ht:=(abs_add_le (I-θ*M) (θ*(M-μ))).trans (add_le_add hI hh)
  nlinarith only [ht]

end PlanarArxiv.Multicore
