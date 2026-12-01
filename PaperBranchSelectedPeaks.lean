import PaperBranchFixedPeaks
import PaperBranchSelectedExterior

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators NNReal
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarArxiv.BoundaryGeometry.HolderGeometry RadialPower.Matching RadialPower.ReducedEquations
local notation "Plane" => PlanarPDE.Plane

theorem selected_both_peak_patterns (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {α:ℝ≥0}
    (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    {N:ℕ} [NeZero N] {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (a:Fin N→Plane) (ha:∀i,a i∈D.region)
    (hout:SelectedOuterLimit A Ξ a) (hpeaks:SelectedPrescribedLocalPeaks A Ξ a) (hk₀:0<k₀)
    (p q:ℕ→ℝ) (hp:∀n,P≤p n) (hpt:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {k:ℝ} (hk:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 k))
    (Z:∀n,Solution D (p n) (q n))
    (hu:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n))) (closure D.region))
    (hv:∀n,EqOn (Z n).v ((A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n))) (closure D.region))
    {r:ℝ} (hr:0<r) (hb₂:∀i,ball (a i) (2*r)⊆D.region)
    (hsep₂:∀i j,i≠j→Disjoint (ball (a i) (2*r)) (ball (a j) (2*r))) :
    PeakPattern D (Finset.univ.image a) (fun n=>(Z n).u) (Real.exp (1/(1+k))) ∧
    PeakPattern D (Finset.univ.image a) (fun n=>(Z n).v) (Real.exp (k/(1+k))) := by
  classical
  have hkpos:0<k:=hk₀.trans_le ((isClosed_Icc.mem_of_tendsto hk (Eventually.of_forall (fun n=>(κ n).property))).1)
  have hball (i:Fin N):closedBall (a i) r⊆D.region:=(closedBall_subset_ball (by linarith : r<2*r)).trans (hb₂ i)
  have hs (i j:Fin N) (hij:i≠j):a j∉closedBall (a i) r:=fun h=>Set.disjoint_left.mp (hsep₂ i j hij)
    (closedBall_subset_ball (by linarith : r<2*r) h) (mem_ball_self (by positivity))
  obtain ⟨oU,oV⟩:=selected_components_vanish D hb hg hholder hα hα1 A Ξ a ha hout hk₀ p hp hpt κ hk
  have ou:VanishesOff D (Finset.univ.image a) (fun n=>(Z n).u):=by
    intro T hT hsub ε he
    filter_upwards [oU T hT hsub ε he] with n hn x hx
    rw [hu n (hsub hx).1]
    exact hn x hx
  have ov:VanishesOff D (Finset.univ.image a) (fun n=>(Z n).v):=by
    intro T hT hsub ε he
    filter_upwards [oV T hT hsub ε he] with n hn x hx
    rw [hv n (hsub hx).1]
    exact hn x hx
  have hex (f:ℕ→Plane→ℝ) (hc:∀n,ContinuousOn (f n) (closure D.region)) (i:Fin N) (n:ℕ) :
      ∃x∈closedBall (a i) r,IsMaxOn (f n) (closedBall (a i) r) x:=
    (isCompact_closedBall _ _).exists_isMaxOn ⟨a i,mem_closedBall_self hr.le⟩ ((hc n).mono ((hball i).trans subset_closure))
  choose xU hxU hmU using hex (fun n=>(Z n).u) (fun n=>(Z n).continuous_u)
  choose xV hxV hmV using hex (fun n=>(Z n).v) (fun n=>(Z n).continuous_v)
  obtain ⟨Q,C,_hQ,_hC,hpks⟩:=hpeaks.leading_log_rate r hr hb₂ hsep₂
  have hh (i:Fin N):Tendsto (fun n=>(Z n).u (xU i n)) atTop (𝓝 (Real.exp (1/(1+k)))) ∧
      Tendsto (fun n=>(Z n).v (xV i n)) atTop (𝓝 (Real.exp (k/(1+k)))):=by
    apply fixed_peak_height_limits (C:=C) hpt hk hkpos
    filter_upwards [hpt.eventually_ge_atTop Q] with n hn
    obtain ⟨u,v,hU,hV,herr⟩:=hpks (p n) (hp n) hn (κ n) i
    have hUmem:=ball_subset_closedBall hU.inside
    have hVmem:=ball_subset_closedBall hV.inside
    rw [←hu n (subset_closure (hball i hUmem)),←hv n (subset_closure (hball i hVmem))] at herr
    have heu:(Z n).u (xU i n)=(Z n).u u:=by
      apply le_antisymm _ (hmU i n hUmem)
      rw [hu n (subset_closure (hball i (hxU i n))),hu n (subset_closure (hball i hUmem))]
      exact hU.maximum _ (hxU i n)
    have hev:(Z n).v (xV i n)=(Z n).v v:=by
      apply le_antisymm _ (hmV i n hVmem)
      rw [hv n (subset_closure (hball i (hxV i n))),hv n (subset_closure (hball i hVmem))]
      exact hV.maximum _ (hxV i n)
    simpa only [heu,hev] using herr
  exact ⟨localized_peak_pattern a hr (Real.exp_pos _) hball hs (fun n=>(Z n).continuous_u) ou xU hxU hmU
      (fun i=>(hh i).1),
    localized_peak_pattern a hr (Real.exp_pos _) hball hs (fun n=>(Z n).continuous_v) ov xV hxV hmV
      (fun i=>(hh i).2)⟩

end PlanarArxiv.BranchSeparation
