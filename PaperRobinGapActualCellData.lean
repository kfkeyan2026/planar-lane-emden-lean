import PaperRobinGapCellData
import PaperIdentificationActualStateCoordinates
import PaperIdentificationCellEnergyFormula
import PaperIdentificationOrderedEnumeration
import PaperRobinGapUniqueLevel
import PaperIdentificationParameterMargins

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual Concentration Multicore
open RadialPower RadialShooting RadialPower.Matching RadialPower.ProjectionCell
local notation "Plane" => PlanarPDE.Plane

theorem physical_cell_data_of_quantized {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁ κ m l u:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hm:2 < m) {k:ℕ} (a:Fin k→Plane) (ha:Function.Injective a) (hi:∀i,a i∈D.region)
    (hen:∀z:closure D.region,z∈Q.atoms.points ↔ ∃i,a i=z):
    Nonempty (PhysicalCellData D hg p q (fun n=>solutionEnergy (Z n)) a l u):=by
  classical
  obtain ⟨hc,e,he⟩:=ordered_energy_atom_enumeration D Q.atoms.points a ha hi
    (atom_image_of_enumeration Q.atoms.points a hi hen)
  subst k
  have hk:k₀≤k₁:=(hratio 0).1.trans (hratio 0).2
  obtain ⟨m₀,γ,hmm,hγ,hγ1,hmγ,hmass⟩:=identification_parameter_margins hJ hk₀ hm
  obtain ⟨ρ,hρ,ξ,hball,hsep,hmax,H⟩:=Q.core_description_exists
  have hr:0<ρ/8:=by positivity
  have hrρ:4*(ρ/8)≤ρ:=by linarith
  have hb:=(Q.enumerated_matching_bounds hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hmγ hmm hmass hρ hball hsep ξ hmax e hr hrρ).1
  obtain ⟨B,hB,hb⟩:=hb
  have hs:∀ᶠn in atTop,∀i,|p n*(peakNormalizedU Z (ξ (e i)) n 0-
    massRatioParameter globalSolution (q n/p n))|≤B:=by
    filter_upwards [hb] with n hn i
    exact ((norm_snd_le (actualMatchingState Z (ξ (e i)) n)).trans
      (norm_le_pi_norm (fun i=>actualMatchingState Z (ξ (e i)) n) i)).trans hn
  have hcoord:=Q.actual_matching_coordinate_errors hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hmγ hmm hmass hρ hball hsep ξ hmax e hr hrρ
  have hf:=Q.actual_cell_energy_formula hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hmγ hmm hmass hρ hball hsep ξ hmax hr hrρ
  obtain ⟨T,_hT,hshift⟩:=hJ.uniform_shift hk₀ hk hB.le
  refine ⟨{
    L:=fun i n=>Real.log (1/peakScale Z (ξ (e i)) n)
    s:=fun i n=>peakNormalizedU Z (ξ (e i)) n 0
    rad:=fun i=>sameCenterRadial Z (ξ (e i)) hp hq
    centers:=fun n i=>ξ (e i) n
    tendsto_centers:=fun i=>(he i) ▸ H.centers (e i) (e i).property
    shape_mem:=?_
    bounded_scale:=⟨B,hB,hb.mono (fun n hn i=>((norm_fst_le (actualMatchingState Z (ξ (e i)) n)).trans
      (norm_le_pi_norm (fun i=>actualMatchingState Z (ξ (e i)) n) i)).trans hn)⟩
    bounded_shift:=⟨B,hB,hs⟩
    coordinates:=hcoord
    energy:=?_ }⟩
  · intro i
    filter_upwards [hpt.eventually_ge_atTop T,hs] with n hpT hn
    have ht:=hshift (p n) (q n/p n) _ hpT (hratio n) (hn i)
    simpa only [mul_div_cancel_left₀ _ (hp₀ n).ne',add_sub_cancel] using ht
  · apply (hf.harmonic_weight_tendsto_zero hpt hp₀ hq₀).congr'
    filter_upwards with n
    let f (z:closure D.region):=cellAmplitudeProduct (p n) (q n) (Real.log (1/peakScale Z (ξ z) n))*
      radialEnergy (sameCenterRadial Z (ξ z) hp hq n)
    have heq:(∑i,f (e i).val)=∑z∈Q.atoms.points,f z:=
      (e.sum_comp (fun i=>f i.val)).trans (Finset.sum_coe_sort Q.atoms.points f)
    change P (p n) (q n)*(p n*solutionEnergy (Z n)-∑z∈Q.atoms.points,f z)=
      P (p n) (q n)*(p n*solutionEnergy (Z n)-∑i,f (e i).val)
    rw [heq]

end PlanarArxiv.RobinGap