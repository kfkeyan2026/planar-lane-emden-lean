import PaperIdentificationSelfCoefficients
import PaperIdentificationInteractionCoefficients
import PaperIdentificationExponentialAlgebra
import PaperIdentificationScalarBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem ExpSmall.of_scale_log_bound {p δ L f:ℕ→ℝ} {γ c C lam:ℝ}
    (hp:Tendsto p atTop atTop) (hc:0<c) (hδ:∀n,0≤δ n)
    (hexp:∀ᶠn in atTop,(δ n)^γ≤Real.exp (-c*p n))
    (hL:Tendsto (fun n=>L n/p n) atTop (𝓝 lam))
    (hf:∀ᶠn in atTop,|f n|≤C*(1+|L n|)*(δ n)^γ) : ExpSmall p f := by
  have hd:ExpSmall p (fun n=>(δ n)^γ):=by
    refine ⟨c,hc,1,zero_lt_one,?_⟩
    simpa only [one_mul,abs_of_nonneg (Real.rpow_nonneg (hδ _) _)] using hexp
  have hlog:ExpSmall p (fun n=>|L n/p n| *(p n*(δ n)^γ)):=
    (hd.mul_p hp).mul_tendsto ((continuous_abs.tendsto lam).comp hL)
  apply ((hd.add hp hlog).mul_tendsto (tendsto_const_nhds (x:=C))).of_le
  filter_upwards [hf,hp.eventually_gt_atTop 0] with n hn hpn
  have he:|L n/p n| *(p n*(δ n)^γ)=|L n| *(δ n)^γ:=by
    rw [abs_div,abs_of_pos hpn]
    field_simp
  rw [he]
  convert hn using 1
  ring

theorem QuantizedFiniteCores.self_green_coefficients_expSmall {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0<γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {a:closure D.region} (ha:a∈Q.atoms.points) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ExpSmall p (fun n=>(q n/peakA Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),
      Perron.green D hg (ξ a n) z*((Z n).v z)^(p n))-
      (massA (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n)-
        tailC (sameCenterRadial Z (ξ a) hp hq n)+peakNormalizedU Z (ξ a) n 0-
        2*Real.pi*massA (sameCenterRadial Z (ξ a) hp hq n)*Perron.robinValue D hg (ξ a n))) ∧
    ExpSmall p (fun n=>(p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),
      Perron.green D hg (ξ a n) z*((Z n).u z)^(q n))-
      (massB (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n)-
        tailD (sameCenterRadial Z (ξ a) hp hq n)-
        2*Real.pi*massB (sameCenterRadial Z (ξ a) hp hq n)*Perron.robinValue D hg (ξ a n))) := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨c,hc,hexp⟩:=H.all_scales_exponentially_small hpt hk hκ hγ
  obtain ⟨C,_hC,hbound⟩:=Q.actual_self_green_coefficients hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ.le hγ1 hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  have hL:=(H.fixed_ratio_scalar_limits hk hκ ha).2.2
  have hd:∀n,0≤peakScale Z (ξ a) n:=fun n=>Real.sqrt_nonneg _
  have he:∀ᶠn in atTop,(peakScale Z (ξ a) n)^γ≤Real.exp (-c*p n):=hexp.mono (fun _ hn=>hn a ha)
  exact ⟨ExpSmall.of_scale_log_bound hpt hc hd he hL (hbound.mono (fun _ hn=>hn.1)),
    ExpSmall.of_scale_log_bound hpt hc hd he hL (hbound.mono (fun _ hn=>hn.2))⟩

theorem QuantizedFiniteCores.interaction_coefficients_expSmall {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0<γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {a:closure D.region} (ha:a∈Q.atoms.points) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ)
    {b:closure D.region} (hb:b∈Q.atoms.points) (hne:b≠a) :
    ExpSmall p (fun n=>(q n/peakA Z (ξ b) n)*(∫z in ball (ξ b n) (2*r),
      Perron.green D hg (ξ a n) z*((Z n).v z)^(p n))-
      2*Real.pi*massA (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n)) ∧
    ExpSmall p (fun n=>(p n/peakB Z (ξ b) n)*(∫z in ball (ξ b n) (2*r),
      Perron.green D hg (ξ a n) z*((Z n).u z)^(q n))-
      2*Real.pi*massB (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n)) := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨c,hc,hexp⟩:=H.all_scales_exponentially_small hpt hk hκ hγ
  have hT:closedBall (a:Plane) ρ⊆D.region:=
    (closedBall_subset_closedBall (by linarith : ρ≤8*ρ)).trans (hball a ha)
  have hobs:∀x∈closedBall (a:Plane) ρ,∀y∈closedBall (b:Plane) (3*ρ),x≠y:=by
    intro x hx y hy he
    have hx':x∈closedBall (a:Plane) (8*ρ):=
      closedBall_subset_closedBall (by linarith : ρ≤8*ρ) hx
    have hy':y∈closedBall (b:Plane) (8*ρ):=
      closedBall_subset_closedBall (by linarith : 3*ρ≤8*ρ) hy
    exact Set.disjoint_left.mp (hsep a ha b hb hne) hx' (he.symm ▸ hy')
  obtain ⟨C,hC,hbound⟩:=Q.actual_interaction_coefficient_moments hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ.le hγ1 hm hmm hmass hρ hball hsep ξ hmax hb hr hrρ (isCompact_closedBall (a:Plane) ρ) hT hobs
  have hu:∀ᶠn in atTop,
      |(q n/peakA Z (ξ b) n)*(∫z in ball (ξ b n) (2*r),Perron.green D hg (ξ a n) z*((Z n).v z)^(p n))-
        2*Real.pi*massA (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n)|≤C*Real.exp (-c*p n) ∧
      |(p n/peakB Z (ξ b) n)*(∫z in ball (ξ b n) (2*r),Perron.green D hg (ξ a n) z*((Z n).u z)^(q n))-
        2*Real.pi*massB (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n)|≤C*Real.exp (-c*p n):=by
    filter_upwards [hbound,hexp,(H.centers a ha).eventually (ball_mem_nhds _ hρ)] with n hn he hξ
    have hx:=hn (ξ a n) (ball_subset_closedBall hξ)
    have he':=mul_le_mul_of_nonneg_left (he b hb) hC.le
    constructor
    · simpa only [mul_comm (Perron.green D hg (ξ a n) (ξ b n))] using hx.1.trans he'
    · simpa only [mul_comm (Perron.green D hg (ξ a n) (ξ b n))] using hx.2.trans he'
  exact ⟨⟨c,hc,C,hC,hu.mono (fun _ hn=>hn.1)⟩,⟨c,hc,C,hC,hu.mono (fun _ hn=>hn.2)⟩⟩

end PlanarArxiv.Multicore
