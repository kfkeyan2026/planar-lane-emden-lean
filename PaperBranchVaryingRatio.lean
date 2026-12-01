import PaperBranchUniformIsolation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.Multicore PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Both supremum errors tend to zero along the full exponent path, even
when the ratio has more than one limit point. -/
theorem bounded_varying_ratio_distances {D:Domain}
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ} (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z W:∀n,Solution D (p n) (q n)) {k₀ k₁:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    (hE:∃B:ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) {S:Finset Plane}
    (hpat:∀ (j:ℕ→ℕ),StrictMono j → ∀k∈Icc k₀ k₁,Tendsto (fun n=>q (j n)/p (j n)) atTop (𝓝 k) →
      PeakPattern D S (fun n=>(W (j n)).u) (Real.exp (1/(1+k))) ∧
      PeakPattern D S (fun n=>(W (j n)).v) (Real.exp (k/(1+k))))
    (hid:IdentifiesAt hg Z W S k₀ k₁) (hne:∀n,¬sameFields (Z n) (W n)) :
    Tendsto (fun n=>
      (componentDistance D (Z n).u (W n).u-Real.exp (1/(1+q n/p n)),
       componentDistance D (Z n).v (W n).v-Real.exp ((q n/p n)/(1+q n/p n)))) atTop (𝓝 (0,0)) := by
  apply tendsto_of_strictMono_further
  intro j hj
  obtain ⟨k,hk,l,hl,ht⟩:=(isCompact_Icc:IsCompact (Icc k₀ k₁)).tendsto_subseq'
    (Eventually.of_forall (fun n=>hr (j n))).frequently
  let J:=j∘l
  have hJ:StrictMono J:=hj.comp hl
  have hkpos:=hk₀.trans_le hk.1
  obtain ⟨hu,hv⟩:=hpat J hJ k hk ht
  obtain ⟨B,hB⟩:=hE
  have hd:=bounded_path_distances hg hconn (hpt.comp hJ.tendsto_atTop) (hqt.comp hJ.tendsto_atTop)
    (fun n=>Z (J n)) (fun n=>W (J n)) hk₀ (fun n=>hr (J n)) hkpos ht
    ⟨B,fun n=>hB (J n)⟩ hu hv (hid.comp hJ) (fun n=>hne (J n))
  have hk' : Tendsto (fun n=>q (J n)/p (J n)) atTop (𝓝 k):=ht
  have hden:=tendsto_const_nhds.add hk' (a:=1)
  have hden0:1+k≠0:=by positivity
  have hA: Tendsto (fun n=>Real.exp (1/(1+q (J n)/p (J n)))) atTop (𝓝 (Real.exp (1/(1+k)))):=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.div hden hden0)
  have hB': Tendsto (fun n=>Real.exp ((q (J n)/p (J n))/(1+q (J n)/p (J n)))) atTop (𝓝 (Real.exp (k/(1+k)))):=
    Real.continuous_exp.continuousAt.tendsto.comp (hk'.div hden hden0)
  refine ⟨l,hl,?_⟩
  simpa only [J,Function.comp_apply,sub_self] using
    (hd.fst_nhds.sub hA).prodMk_nhds (hd.snd_nhds.sub hB')

end PlanarArxiv.BranchSeparation
