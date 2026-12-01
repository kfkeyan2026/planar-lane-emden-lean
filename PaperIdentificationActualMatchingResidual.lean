import PaperIdentificationCoefficientAccuracy
import PaperIdentificationExteriorAccuracy
import PaperIdentificationFiniteRowAccuracy
import PaperIdentificationNormalizedGreenRow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_matching_residual_expSmall {D:Domain}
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
    ExpSmall p (fun n=>q n+tailC (sameCenterRadial Z (ξ a) hp hq n)-
      massA (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n)+
      2*Real.pi*massA (sameCenterRadial Z (ξ a) hp hq n)*Perron.robinValue D hg (ξ a n)-
      2*Real.pi*∑b∈Q.atoms.points.erase a,(peakA Z (ξ b) n/peakA Z (ξ a) n)*
        massA (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n)) ∧
    ExpSmall p (fun n=>p n+tailD (sameCenterRadial Z (ξ a) hp hq n)-
      massB (sameCenterRadial Z (ξ a) hp hq n)*Real.log (1/peakScale Z (ξ a) n)+
      2*Real.pi*massB (sameCenterRadial Z (ξ a) hp hq n)*Perron.robinValue D hg (ξ a n)-
      2*Real.pi*∑b∈Q.atoms.points.erase a,(peakB Z (ξ b) n/peakB Z (ξ a) n)*
        massB (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n)) := by
  classical
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  have hself:=Q.self_green_coefficients_expSmall hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  have hcross (b:closure D.region) (hb:b∈Q.atoms.points.erase a):=
    Q.interaction_coefficients_expSmall hconn hp hq hpt hqt hk₀ hratio hκ hJ
      hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
      (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1
  have houter:=H.normalized_exterior_expSmall Q.atoms hpt hqt hk₀ hratio hκ ha (by positivity : 0<2*r)
  have hrow:=H.actual_center_green_rows hp₀ hq₀ hρ hball hsep hr (by linarith : 2*r≤ρ)
  have hA:=H.fixed_ratio_scalar_limits hk hκ ha
  have ratioU (b:closure D.region) (hb:b∈Q.atoms.points.erase a):
      ∃t,Tendsto (fun n=>peakA Z (ξ b) n/peakA Z (ξ a) n) atTop (𝓝 t):=
    ⟨_,(H.fixed_ratio_scalar_limits hk hκ (Finset.mem_erase.mp hb).2).1.div hA.1 (Real.exp_pos _).ne'⟩
  have ratioV (b:closure D.region) (hb:b∈Q.atoms.points.erase a):
      ∃t,Tendsto (fun n=>peakB Z (ξ b) n/peakB Z (ξ a) n) atTop (𝓝 t):=
    ⟨_,(H.fixed_ratio_scalar_limits hk hκ (Finset.mem_erase.mp hb).2).2.1.div hA.2.1 (Real.exp_pos _).ne'⟩
  have hU:=ExpSmall.of_finite_green_row Q.atoms.points a hpt
    q (fun n=>peakNormalizedU Z (ξ a) n 0) (fun n=>massA (sameCenterRadial Z (ξ a) hp hq n))
    (fun n=>Real.log (1/peakScale Z (ξ a) n)) (fun n=>tailC (sameCenterRadial Z (ξ a) hp hq n))
    (fun n=>Perron.robinValue D hg (ξ a n))
    (fun n b=>(q n/peakA Z (ξ b) n)*(∫z in ball (ξ b n) (2*r),Perron.green D hg (ξ a n) z*((Z n).v z)^(p n)))
    (fun n b=>peakA Z (ξ b) n/peakA Z (ξ a) n)
    (fun n b=>2*Real.pi*massA (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n))
    (fun n=>(q n/peakA Z (ξ a) n)*(∫z in D.region\⋃b∈Q.atoms.points,ball (ξ b n) (2*r),
      Perron.green D hg (ξ a n) z*((Z n).v z)^(p n)))
    (hrow.mono (fun _ hn=>(hn a ha).1)) hself.1 (fun b hb=>(hcross b hb).1) ratioU houter.1
  have hV:=ExpSmall.of_finite_green_row Q.atoms.points a hpt
    p (fun _=>0) (fun n=>massB (sameCenterRadial Z (ξ a) hp hq n))
    (fun n=>Real.log (1/peakScale Z (ξ a) n)) (fun n=>tailD (sameCenterRadial Z (ξ a) hp hq n))
    (fun n=>Perron.robinValue D hg (ξ a n))
    (fun n b=>(p n/peakB Z (ξ b) n)*(∫z in ball (ξ b n) (2*r),Perron.green D hg (ξ a n) z*((Z n).u z)^(q n)))
    (fun n b=>peakB Z (ξ b) n/peakB Z (ξ a) n)
    (fun n b=>2*Real.pi*massB (sameCenterRadial Z (ξ b) hp hq n)*Perron.green D hg (ξ a n) (ξ b n))
    (fun n=>(p n/peakB Z (ξ a) n)*(∫z in D.region\⋃b∈Q.atoms.points,ball (ξ b n) (2*r),
      Perron.green D hg (ξ a n) z*((Z n).u z)^(q n)))
    (hrow.mono (fun _ hn=>by simpa only [add_zero] using (hn a ha).2))
    (by simpa only [add_zero] using hself.2) (fun b hb=>(hcross b hb).2) ratioV houter.2
  constructor
  · apply hU.congr
    refine Eventually.of_forall (fun n=>?_)
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring
  · apply hV.congr
    refine Eventually.of_forall (fun n=>?_)
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring

end PlanarArxiv.Multicore
