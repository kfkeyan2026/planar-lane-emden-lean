import PaperIdentificationEnergyCorrection
import PaperIdentificationCellEnergyFormula
import PaperRadialEnergyLimit
import PaperIdentificationEnumeratedBounds
import PaperIdentificationFiniteVectorBounds
import PaperIdentificationActualMatchingResidual
import PaperIdentificationMatchingWindow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting RadialPower.Matching
open RadialShooting RobinGap Concentration PlanarPDE.LeastEnergy.Actual RadialPower.ProjectionCell
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.log_energy_correction {D:Domain}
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
    (e:Fin Q.atoms.points.card≃{a // a∈Q.atoms.points})
    {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃C>0,∀ᶠn in atTop,|P (p n) (q n)*solutionEnergy (Z n)/(atomMass*(Q.atoms.points.card:ℝ))-
      (1-2*Real.log (P (p n) (q n))/P (p n) (q n))|≤C/P (p n) (q n):=by
  classical
  let _ : NeZero Q.atoms.points.card:=⟨(Finset.card_pos.mpr Q.nonempty).ne'⟩
  let K n:=q n/p n
  let S i n:=actualMatchingState Z (ξ (e i)) n
  let J i n:=radialEnergy (sameCenterRadial Z (ξ (e i)) hp hq n)
  obtain ⟨B,hB,hbound⟩:=(Q.enumerated_matching_bounds hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax e hr hrρ).1
  have hb : ∀ᶠn in atTop,∀i,|(S i n).1|≤B ∧ |(S i n).2|≤B:=by
    filter_upwards [hbound] with n hn i
    have hi:= (norm_le_pi_norm (fun i=>S i n) i).trans hn
    change max |(S i n).1| |(S i n).2| ≤ B at hi
    exact max_le_iff.mp hi
  have hqeq (n:ℕ):K n*p n=q n:=div_mul_cancel₀ _ (hp₀ n).ne'
  have hk: k₀≤k₁:=(hratio 0).1.trans (hratio 0).2
  have ht:0<κ:=hk₀.trans_le (isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)).1
  obtain ⟨T,C,_hT,hC,hrate⟩:=uniform_radial_energy_actual_rate hJ hk₀ hk
    (show 2 < m by linarith) hB.le
  have hrate' (n:ℕ) (hn:T≤p n) (s:ℝ)
      (hs:|p n*(s-massRatioParameter globalSolution (K n))|≤B)
      (a:PowerSolution (p n) (q n) s): |radialEnergy a-2*Real.pi*radialB (K n)|≤C/p n:=by
    have hh:=hrate (p n) hn (K n) (hratio n) s hs (hp n)
    rw [hqeq n] at hh
    exact (hh (hq n) a).2
  have hJrate:∃C>0,∀ᶠn in atTop,∀i,|J i n-2*Real.pi*radialB (K n)|≤C/p n:=by
    refine ⟨C,hC,?_⟩
    filter_upwards [hb,hpt.eventually_ge_atTop T] with n hn hpT i
    exact hrate' n hpT _ (hn i).2 (sameCenterRadial Z (ξ (e i)) hp hq n)
  have he:=Q.actual_cell_energy_formula hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax hr hrρ
  have he' := ((he.mul_p hpt).tendsto_zero hpt).abs.eventually
    (gt_mem_nhds (show |(0:ℝ)|<1 by norm_num))
  have henergy:∃C>0,∀ᶠn in atTop,|p n*solutionEnergy (Z n)-
      ∑i,cellAmplitudeProduct (p n) (K n*p n)
        (p n*concentrationRate (K n)+(S i n).1)*J i n|≤C/p n:=by
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [he'] with n hn
    let f (a:closure D.region):=amplitudeU (p n) (q n) (Real.log (1/peakScale Z (ξ a) n))*
      amplitudeV (p n) (q n) (Real.log (1/peakScale Z (ξ a) n))*radialEnergy (sameCenterRadial Z (ξ a) hp hq n)
    have hsum:(∑i,f (e i).val)=∑a∈Q.atoms.points,f a:=
      (e.sum_comp (fun i=>f i.val)).trans (Finset.sum_coe_sort Q.atoms.points f)
    simp only [S,K,actual_matching_scale_identity,div_mul_cancel₀ _ (hp₀ n).ne',cellAmplitudeProduct,J]
    change |p n*solutionEnergy (Z n)-∑i,f (e i).val|≤1/p n
    rw [hsum]
    apply (le_div_iff₀ (hp₀ n)).mpr
    change |p n*(p n*solutionEnergy (Z n)-∑a∈Q.atoms.points,f a)|<1 at hn
    rw [abs_mul,abs_of_pos (hp₀ n),mul_comm] at hn
    exact hn.le
  obtain ⟨C',hC',hfinal⟩:=cell_sum_log_energy_correction hk₀ hk hB.le p K
    (fun n=>solutionEnergy (Z n)) (fun i n=>(S i n).1) J hpt hratio (hb.mono (fun n hn i=>(hn i).1))
    hκ ht hJrate henergy
  refine ⟨C',hC',?_⟩
  filter_upwards [hfinal] with n hn
  simpa only [hqeq] using hn

end PlanarArxiv.Multicore