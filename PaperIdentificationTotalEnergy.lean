import PaperIdentificationActualCoreEnergy
import PaperIdentificationEnergyPartition
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_total_cell_energy {D:Domain}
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
    {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ExpSmall p (fun n=>p n*solutionEnergy (Z n)-
      ∑a∈Q.atoms.points,peakA Z (ξ a) n*peakB Z (ξ a) n*
        (∫y:Plane,normalizedEnergySource (q n) ((sameCenterRadial Z (ξ a) hp hq n).u ‖y‖))) := by
  classical
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  obtain ⟨c,hc,hexp⟩:=H.all_scales_exponentially_small hpt (hk₀.trans_le hkI.1) hκ hγ
  let J:=fun a n=>peakA Z (ξ a) n*peakB Z (ξ a) n*
    (∫y:Plane,normalizedEnergySource (q n) ((sameCenterRadial Z (ξ a) hp hq n).u ‖y‖))
  let e:=fun a n=>p n*(∫z in ball (ξ a n) (2*r),((Z n).u z)^(q n+1))-J a n
  have he (a:closure D.region) (ha:a∈Q.atoms.points):ExpSmall p (e a):=by
    obtain ⟨C,hC,herr⟩:=Q.actual_core_energy hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ.le hγ1
      hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
    refine ⟨c,hc,C,hC,?_⟩
    filter_upwards [herr,hexp] with n hn hd
    exact hn.2.2.1.trans (mul_le_mul_of_nonneg_left (hd a ha) hC.le)
  have hsum:=ExpSmall.finset_sum Q.atoms.points hpt e he
  obtain ⟨C,hC,houter⟩:=Q.atoms.moving_exterior_energy_decay hpt hqt hk₀ hratio ξ H.centers
    (show 0<2*r by positivity)
  have hout:ExpSmall p (fun n=>p n*(∫z in D.region\⋃a∈Q.atoms.points,ball (ξ a n) (2*r),
      ((Z n).u z)^(q n+1))):=⟨1,zero_lt_one,C,hC,houter 1 zero_le_one⟩
  apply (hsum.add hpt hout).congr
  filter_upwards with n
  have hsub (a:closure D.region) (ha:a∈Q.atoms.points):
      ball (ξ a n) (2*r)⊆closedBall (a:Plane) (8*ρ):=by
    intro y hy
    have ht:=dist_triangle y (ξ a n) (a:Plane)
    have hc:=mem_closedBall.mp (hmax a ha n).1
    have hy':=mem_ball.mp hy
    rw [mem_closedBall]
    linarith
  have hin (a:closure D.region) (ha:a∈Q.atoms.points):ball (ξ a n) (2*r)⊆D.region:=
    (hsub a ha).trans (hball a ha)
  have hd (a:closure D.region) (ha:a∈Q.atoms.points) (b:closure D.region) (hb:b∈Q.atoms.points) (hab:a≠b):
      Disjoint (ball (ξ a n) (2*r)) (ball (ξ b n) (2*r)):=
    (hsep a ha b hb hab.symm).mono (hsub a ha) (hsub b hb)
  have hi:IntegrableOn (fun z=>((Z n).u z)^(q n+1)) D.region:=
    (((Z n).continuous_u.rpow_const (fun _ _=>Or.inr (by linarith [hq₀ n] : 0≤q n+1))).integrableOn_compact
      D.compact).mono_set subset_closure
  have hpart:=finite_core_integral_partition D.region hi Q.atoms.points (fun a=>ξ a n) (2*r) hin hd
  have henergy:solutionEnergy (Z n)=∫z in D.region,((Z n).u z)^(q n+1):=
    (LevelTest.solution_energy D (hp n) (hq n) (Z n)).2.1.trans
      (LevelTest.solution_energy D (hp n) (hq n) (Z n)).2.2
  change (∑a∈Q.atoms.points,e a n)+p n*(∫z in D.region\⋃a∈Q.atoms.points,ball (ξ a n) (2*r),
    ((Z n).u z)^(q n+1))=p n*solutionEnergy (Z n)-∑a∈Q.atoms.points,J a n
  dsimp only [e]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,henergy,hpart]
  ring

end PlanarArxiv.Multicore
