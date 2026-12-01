import PaperRobinGapActualCellData
import PaperRobinGapPhysicalCellSums
import PaperRobinGapCellAmplitudeLimit

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual Concentration Multicore
open RadialPower RadialShooting RadialPower.Matching RadialPower.ProjectionCell
open RadialPower.ReducedEquations PlanarArxiv.Construction
local notation "Plane" => PlanarPDE.Plane

theorem physical_gap_of_paired_data {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {k:ℕ} {k₀ k₁ κ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hm:2 < m) {p q E M:ℕ→ℝ} (hp:∀n,1<p n) (hq:∀n,1<q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hr:∀n,q n/p n∈Icc k₀ k₁) (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    {a:Fin k→Plane} (ha:a∈admissibleConfigurations k D.region) {z:Plane} (hz:z∈D.region)
    (hminz:Perron.robinValue D hg z=sInf (Perron.robinValue D hg '' D.region))
    (X:PhysicalCellData D hg p q E a l u)
    (Y:PhysicalCellData D hg p q M (fun _:Fin 1=>z) l u)
    (hmin:Tendsto (fun n=>P (p n) (q n)*M n) atTop (𝓝 atomMass)):
    Tendsto (fun n=>(P (p n) (q n))^2*(E n-(k:ℝ)*M n)) atTop
      (𝓝 (valueGap D hg k (actualInteractionEnergy D hg a))):=by
  classical
  let K n:=q n/p n
  let R:=Perron.robinValue D hg
  let G:=Perron.green D hg
  let Δ (i:Fin k):=configurationPhi R G a i-R z
  let w n:=P (p n) (q n)
  have hp₀ n:=zero_lt_one.trans (hp n)
  have hq₀ n:=zero_lt_one.trans (hq n)
  have hqp n:q n=K n*p n:=(div_mul_cancel₀ _ (hp₀ n).ne').symm
  have hk:k₀≤k₁:=(hr 0).1.trans (hr 0).2
  have hK:0<κ:=hk₀.trans_le (isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hr)).1
  have hzcfg:(fun _:Fin 1=>z)∈admissibleConfigurations 1 D.region:=
    ⟨fun _=>hz,fun i j h=>(h (Subsingleton.elim i j)).elim⟩
  have hφx:=configuration_phi_tendsto D hg ha X.tendsto_centers
  have hφy:=configuration_phi_tendsto D hg hzcfg Y.tendsto_centers (0:Fin 1)
  have hφz:configurationPhi R G (fun _:Fin 1=>z) 0=R z:=by
    simp [configurationPhi,Finset.univ_unique]
  obtain ⟨C,hC,hx⟩:=X.coordinates
  obtain ⟨D₁,hD,hy⟩:=Y.coordinates
  have hpair:∀ᶠn in atTop,∀i,
      |X.L i n-Y.L 0 n-2*Real.pi*(configurationPhi R G (X.centers n) i-configurationPhi R G (Y.centers n) 0)|≤(C+D₁)/p n ∧
      |X.s i n-Y.s 0 n|≤(C+D₁)/(p n)^2:=by
    filter_upwards [hx,hy] with n hn hn' i
    apply matched_core_ground_comparison (s₀:=massRatioParameter globalSolution (q n/p n)+radialT (q n/p n)/p n) (hn i).1 (hn' 0).1
    · simpa only [sub_add_eq_sub_sub] using (hn i).2
    · simpa only [sub_add_eq_sub_sub] using (hn' 0).2
  have hsmall:Tendsto (fun n=>(C+D₁)/p n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp hpt).const_mul (C+D₁)
  have hL i:Tendsto (fun n=>X.L i n-Y.L 0 n) atTop (𝓝 (2*Real.pi*Δ i)):=by
    have hdiff:=squeeze_zero_norm' (f:=fun n=>X.L i n-Y.L 0 n-2*Real.pi*(configurationPhi R G (X.centers n) i-configurationPhi R G (Y.centers n) 0)) (hpair.mono (fun n hn=>(hn i).1)) hsmall
    have hbase:=((hφx i).sub hφy).const_mul (2*Real.pi)
    rw [show configurationPhi (Perron.robinValue D hg) (Perron.green D hg) (fun _:Fin 1=>z) 0=R z from hφz] at hbase
    simpa only [zero_add,sub_add_cancel,Δ,R,G] using hdiff.add hbase
  have hw:∀ᶠn in atTop,|w n|≤2*p n:=by
    filter_upwards with n
    dsimp [w,P]
    rw [abs_of_nonneg (by positivity [hp₀ n,hq₀ n])]
    apply (div_le_iff₀ (add_pos (hp₀ n) (hq₀ n))).mpr
    nlinarith [sq_nonneg (p n)]
  let A i n:PowerSolution (p n) (K n*p n) (X.s i n):=hqp n ▸ X.rad i n
  let B n:PowerSolution (p n) (K n*p n) (Y.s 0 n):=hqp n ▸ Y.rad 0 n
  have hA i n:radialEnergy (A i n)=radialEnergy (X.rad i n):=radial_energy_cast_exponent (hqp n) _
  have hB n:radialEnergy (B n)=radialEnergy (Y.rad 0 n):=radial_energy_cast_exponent (hqp n) _
  have hshape i:Tendsto (fun n=>w n*(radialEnergy (X.rad i n)-radialEnergy (Y.rad 0 n))) atTop (𝓝 0):=by
    have hh:=scaled_radial_energy_shape_difference_tendsto_zero hJ hk₀ hm
      (add_pos hC hD).le (show 0≤(2:ℝ) by norm_num) hpt (Eventually.of_forall hr)
      (X.shape_mem i) (Y.shape_mem 0) (hpair.mono (fun n hn=>(hn i).2)) hw (A i) B
    simpa only [hA,hB] using hh
  obtain ⟨S,hS,hs⟩:=Y.bounded_shift
  have hbase:=radial_energy_actual_tendsto hJ hk₀ hk hm hS.le hK hpt hκ (Eventually.of_forall hr)
    (hs.mono (fun n hn=>hn 0)) hp (fun n=>hqp n ▸ hq n) B
  obtain ⟨T,hT,ht⟩:=Y.bounded_scale
  have hprod:=cell_product_limit_of_bounded_scale hk₀ hκ hK hpt hp₀ hr hT.le (ht.mono (fun n hn=>hn 0))
  have hY:Tendsto (fun n=>w n*(p n*M n-cellAmplitudeProduct (p n) (q n) (Y.L 0 n)*radialEnergy (Y.rad 0 n))) atTop (𝓝 0):=by
    simpa only [Fin.sum_univ_one] using Y.energy
  have hgap:=physical_gap_of_cell_sums p q E M (Y.L 0) (fun n=>radialEnergy (Y.rad 0 n))
    X.L (fun i n=>radialEnergy (X.rad i n)) Δ hpt hqt hL (Real.exp_pos 1) hbase.2 hprod
    (by simpa only [hB] using hbase.1) hshape X.energy hY hmin
  have hval:(∑i,Δ i)=actualInteractionEnergy D hg a-(k:ℝ)*sInf (R '' D.region):=by
    simp only [Δ,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show R z=sInf (R '' D.region) from hminz]
    rfl
  simpa only [valueGap,hval,R] using hgap

end PlanarArxiv.RobinGap