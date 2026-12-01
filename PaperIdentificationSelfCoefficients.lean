import PaperIdentificationRegularCoefficients
import PaperIdentificationActualSingularMoments
import PaperIdentificationCoreGreenSplit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem split_coefficient_error {g s h a b C D L ε:ℝ}
    (he:g=s-h) (hs:|s-a|≤C*L*ε) (hh:|h-b|≤D*ε)
    (hD:0≤D) (hL:1≤L) (hε:0≤ε) : |g-(a-b)|≤(C+D)*L*ε := by
  have hid:g-(a-b)=(s-a)-(h-b):=by rw [he]; ring
  rw [hid]
  calc
    _ ≤ |s-a|+|h-b| := abs_sub _ _
    _ ≤ C*L*ε+D*ε := add_le_add hs hh
    _ ≤ C*L*ε+D*L*ε := by nlinarith only [mul_nonneg hD hε,hL]
    _ = _ := by ring

theorem QuantizedFiniteCores.actual_self_green_coefficients {D:Domain}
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
          Perron.green D hg (ξ a n) z*((Z n).v z)^(p n))-
        (massA sol*L-tailC sol+peakNormalizedU Z (ξ a) n 0-
          2*Real.pi*massA sol*Perron.robinValue D hg (ξ a n))|≤
          C*(1+|L|)*(peakScale Z (ξ a) n)^γ ∧
      |(p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),
          Perron.green D hg (ξ a n) z*((Z n).u z)^(q n))-
        (massB sol*L-tailD sol-2*Real.pi*massB sol*Perron.robinValue D hg (ξ a n))|≤
          C*(1+|L|)*(peakScale Z (ξ a) n)^γ := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hT:closedBall (a:Plane) ρ⊆D.region:=
    (closedBall_subset_closedBall (by linarith : ρ≤8*ρ)).trans (hball a ha)
  obtain ⟨CS,hCS,hSing⟩:=Q.actual_singular_core_moments hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  obtain ⟨CR,hCR,hReg⟩:=Q.actual_regular_coefficient_moments hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ (isCompact_closedBall (a:Plane) ρ) hT
  refine ⟨CS+CR,by positivity,?_⟩
  filter_upwards [hSing,hReg,(H.centers a ha).eventually (ball_mem_nhds _ hρ),H.normalization a ha]
    with n hs hr' hξ hN
  have hx:=ball_subset_closedBall hξ
  have hlocal:closedBall (ξ a n) (2*r)⊆D.region:=by
    intro z hz
    apply hball a ha
    have ht:=dist_triangle z (ξ a n) (a:Plane)
    have h1:=mem_closedBall.mp hz
    have h2:=mem_ball.mp hξ
    exact mem_closedBall.mpr (by linarith)
  have hGU:=(actual_core_green_split D hg
    ((Z n).continuous_v.rpow_const (fun _ _=>Or.inr (hp₀ n).le)) (hT hx) hlocal).2.2
  have hGV:=(actual_core_green_split D hg
    ((Z n).continuous_u.rpow_const (fun _ _=>Or.inr (hq₀ n).le)) (hT hx) hlocal).2.2
  have heU:=congrArg (fun t=>(q n/peakA Z (ξ a) n)*t) hGU
  have heV:=congrArg (fun t=>(p n/peakB Z (ξ a) n)*t) hGV
  simp only [mul_sub] at heU heV
  have hh:=hr' (ξ a n) hx
  constructor
  · simpa only [Perron.robinValue_eq_regularValue_diagonal,mul_comm (Perron.regularValue D hg (ξ a n) (ξ a n))]
      using split_coefficient_error heU hs.1 hh.1 hCR.le
        (by linarith [abs_nonneg (Real.log (1/peakScale Z (ξ a) n))])
        (Real.rpow_nonneg hN.2.2.1.le γ)
  · simpa only [Perron.robinValue_eq_regularValue_diagonal,mul_comm (Perron.regularValue D hg (ξ a n) (ξ a n))]
      using split_coefficient_error heV hs.2 hh.2 hCR.le
        (by linarith [abs_nonneg (Real.log (1/peakScale Z (ξ a) n))])
        (Real.rpow_nonneg hN.2.2.1.le γ)

end PlanarArxiv.Multicore
