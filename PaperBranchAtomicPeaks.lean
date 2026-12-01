import PaperBranchPeakPattern
import PaperProposition516

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology ENNReal
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarArxiv.Multicore PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

def swapEnergyAtoms {D:Domain} {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n}
    {Z:∀n,Solution D (p n) (q n)} (A:EnergyAtoms D p q hp hq Z) :
    EnergyAtoms D q p hq hp (fun n=>(Z n).exchange) where
  points:=A.points
  inside:=A.inside
  weightV:=A.weightU
  weightU:=A.weightV
  positiveV:=A.positiveU
  positiveU:=A.positiveV
  measureV:=A.measureU
  measureU:=A.measureV
  atomicV:=A.atomicU
  atomicU:=A.atomicV
  limitV:=by
    have he (n:ℕ):P (q n) (p n)=P (p n) (q n):=by unfold P; ring
    simpa only [he,Solution.exchange] using A.limitU
  limitU:=by
    have he (n:ℕ):P (q n) (p n)=P (p n) (q n):=by unfold P; ring
    simpa only [he,Solution.exchange] using A.limitV

theorem atomic_second_peak_pattern (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n} (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    {Z:∀n,Solution D (p n) (q n)} {k₀ k₁ κ:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    (hk:0<κ) (ht:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) (A:EnergyAtoms D p q hp hq Z)
    (hne:A.points.Nonempty) :
    PeakPattern D (A.points.image Subtype.val) (fun n=>(Z n).v) (Real.exp (κ/(1+κ))) := by
  classical
  let J:Type:=↥A.points
  let : Nonempty J:=by obtain ⟨a,ha⟩:=hne; exact ⟨⟨a,ha⟩⟩
  let a:J→Plane:=fun i=>(i.val:Plane)
  have hS:(A.points.image Subtype.val:Set Plane)=range a:=by
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hx
      exact ⟨⟨b,hb⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩
  obtain ⟨ρ,hρ,hball,hsep⟩:=finite_cores_eight_radius D A.points A.inside
  obtain ⟨ξ,hξ⟩:=finite_cores_peak_selection Z A.points hρ hball
  have h4:0<4*ρ:=by positivity
  have hmem (i:J) (n:ℕ):ξ i.val n∈D.region:=
    hball _ i.property (closedBall_subset_closedBall (by linarith : 4*ρ≤8*ρ) (hξ _ i.property n).1)
  have hmax (i:J) (n:ℕ):IsMaxOn (Z n).v (closedBall (a i) (4*ρ)) (ξ i.val n):=(hξ i.val i.property n).2
  have hsep' (i:J) (b:closure D.region) (hb:b∈A.points) (hbi:b≠i.val):4*ρ<dist b i.val:=by
    by_contra! h
    exact Set.disjoint_left.mp (hsep i.val i.property b hb hbi)
      (mem_closedBall.mpr (show dist (b:Plane) (a i)≤8*ρ by change dist b i.val≤_; linarith))
      (mem_closedBall_self (by positivity))
  apply peakPattern_of_ball_maxima D a (A.points.image Subtype.val) hS _ (fun n=>(Z n).continuous_v)
    h4 (Real.exp_pos _) _ (fun i=>ξ i.val)
  · exact fun i=>Eventually.of_forall (fun n=>subset_closure (hmem i n))
  · intro i
    exact (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hr A i.property h4
      ((closedBall_subset_closedBall (by linarith : 4*ρ≤8*ρ)).trans (hball _ i.property))
      (hsep' i) (ξ i.val) (fun n=>(hξ _ i.property n).1) (hmax i)).1
  · intro i
    have herr:=actual_v_peak_full_scalar_limits D hg hconn p q hp hq hpt hqt Z hk₀ hr A i.property h4
      (by convert hball _ i.property using 2; ring) (hsep' i) (ξ i.val)
      (fun n=>(hξ _ i.property n).1) (hmax i)
    have he:Tendsto (fun n=>peakB Z (ξ i.val) n-Real.exp ((q n/p n)/(1+q n/p n))) atTop (𝓝 0):=
      herr.snd_nhds.fst_nhds
    have hb:=Real.continuous_exp.continuousAt.tendsto.comp
      (ht.div (tendsto_const_nhds.add ht) (show 1+κ≠0 by positivity))
    simpa only [Function.comp_def,Pi.add_apply,Pi.div_apply,sub_add_cancel,zero_add,peakB] using he.add hb
  · exact fun i=>Eventually.of_forall (hmax i)
  · intro K hK hKS ε hε
    have haway (b:closure D.region) (hb:b∈A.points) (h:b.val∈K):False:=
      (hKS h).2 (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
    have hz:=A.off_atoms_compact_vanish hpt hqt hk₀ (fun n=>(hr n).1) hK
      (fun x hx=>(hKS hx).1) haway ε hε
    filter_upwards [hz] with n hn x hx
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hn x hx)

theorem atomic_both_peak_patterns (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n} (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    {Z:∀n,Solution D (p n) (q n)} {k₀ k₁ κ:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    (hk:0<κ) (ht:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) (A:EnergyAtoms D p q hp hq Z) (hne:A.points.Nonempty) :
    PeakPattern D (A.points.image Subtype.val) (fun n=>(Z n).u) (Real.exp (1/(1+κ))) ∧
    PeakPattern D (A.points.image Subtype.val) (fun n=>(Z n).v) (Real.exp (κ/(1+κ))) := by
  refine ⟨?_,atomic_second_peak_pattern D hg hconn hpt hqt hk₀ hr hk ht A hne⟩
  have hk₁:0<k₁:=(div_pos (hq 0) (hp 0)).trans_le (hr 0).2
  have hr' (n:ℕ):p n/q n∈Icc k₁⁻¹ k₀⁻¹:=by
    rw [←inv_div]
    exact ⟨inv_anti₀ (div_pos (hq n) (hp n)) (hr n).2,inv_anti₀ hk₀ (hr n).1⟩
  have ht':Tendsto (fun n=>p n/q n) atTop (𝓝 κ⁻¹):=by simpa only [inv_div] using ht.inv₀ hk.ne'
  have h:=atomic_second_peak_pattern D hg hconn hqt hpt (inv_pos.mpr hk₁) hr' (inv_pos.mpr hk) ht'
    (swapEnergyAtoms A) hne
  have he:κ⁻¹/(1+κ⁻¹)=1/(1+κ):=by field_simp; ring
  rwa [he] at h

end PlanarArxiv.BranchSeparation
