import PaperBranchSequenceIdentification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.Multicore PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

private theorem eventually_fixed_component {a b:ℕ→ℝ} {d:ℝ} (h:∀n,min (a n) (b n)≤d) :
    ∃j:ℕ→ℕ,StrictMono j ∧ ((∀n,a (j n)≤d) ∨ (∀n,b (j n)≤d)) := by
  by_cases hf:∃ᶠn in atTop,a n≤d
  · obtain ⟨j,hj,hh⟩:=extraction_of_frequently_atTop hf
    exact ⟨j,hj,Or.inl hh⟩
  · have he:∀ᶠn in atTop,¬a n≤d:=not_frequently.mp hf
    have hb:=he.mono (fun n hn=>(min_le_iff.mp (h n)).resolve_left hn)
    obtain ⟨j,hj,hh⟩:=extraction_of_frequently_atTop hb.frequently
    exact ⟨j,hj,Or.inr hh⟩

theorem no_distinct_close_path {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ} (hp:∀n,0<p n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z W:∀n,Solution D (p n) (q n)) {k₀ k₁ k d:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    (hk:0<k) (ht:Tendsto (fun n=>q n/p n) atTop (𝓝 k)) (hd:d<1)
    {S:Finset Plane} (hS:∀a∈S,a∈D.region)
    (hU:PeakPattern D S (fun n=>(W n).u) (Real.exp (1/(1+k))))
    (hV:PeakPattern D S (fun n=>(W n).v) (Real.exp (k/(1+k))))
    (hid:IdentifiesAt hg Z W S k₀ k₁) (hne:∀n,¬sameFields (Z n) (W n))
    (hclose:∀n,min (componentDistance D (Z n).u (W n).u) (componentDistance D (Z n).v (W n).v)≤d) :
    False := by
  obtain ⟨j,hj,hcomp⟩:=eventually_fixed_component hclose
  have hoU:=hU.comp hj.tendsto_atTop
  have hoV:=hV.comp hj.tendsto_atTop
  obtain ⟨B,_hB,hE⟩:=energy_bound_of_one_close_component D hg hconn (fun n=>hp (j n))
    (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) (fun n=>Z (j n)) hk₀
    (fun n=>hr (j n)) hd hS (fun n=>(W (j n)).u) (fun n=>(W (j n)).v)
    (fun n=>(W (j n)).continuous_u) (fun n=>(W (j n)).continuous_v) hoU.exterior hoV.exterior
    (hcomp.imp Eventually.of_forall Eventually.of_forall)
  have hdist:=bounded_path_distances hg hconn (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    (fun n=>Z (j n)) (fun n=>W (j n)) hk₀ (fun n=>hr (j n)) hk (ht.comp hj.tendsto_atTop)
    ⟨B,hE⟩ hoU hoV (hid.comp hj) (fun n=>hne (j n))
  have ha:1<Real.exp (1/(1+k)):=Real.one_lt_exp_iff.mpr (by positivity)
  have hb:1<Real.exp (k/(1+k)):=Real.one_lt_exp_iff.mpr (by positivity)
  rcases hcomp with hu|hv
  · exact (not_le_of_gt (hd.trans ha)) (le_of_tendsto hdist.fst_nhds (Eventually.of_forall hu))
  · exact (not_le_of_gt (hd.trans hb)) (le_of_tendsto hdist.snd_nhds (Eventually.of_forall hv))

/-- Converts the contradiction for actual paths with a converging ratio into
one threshold uniform in the exponent ratio and in the competing solution. -/
theorem uniform_isolation_of_path_contradiction {D:Domain} {k₀ k₁ P d:ℝ}
    (W:(p:ℝ)→P≤p→(κ:Icc k₀ k₁)→Solution D p ((κ:ℝ)*p))
    (hpath:∀ (p:ℕ→ℝ) (hp:∀n,P≤p n),Tendsto p atTop atTop → (∀n,0<p n) →
      ∀ (κ:ℕ→Icc k₀ k₁) (k:ℝ),k∈Icc k₀ k₁→Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 k) →
      ∀Z:∀n,Solution D (p n) ((κ n:ℝ)*p n),
      (∀n,¬sameFields (Z n) (W (p n) (hp n) (κ n))) →
      (∀n,min (componentDistance D (Z n).u (W (p n) (hp n) (κ n)).u)
        (componentDistance D (Z n).v (W (p n) (hp n) (κ n)).v)≤d)→False) :
    ∃Q:ℝ,P≤Q ∧ ∀p hp,Q≤p→∀(κ:Icc k₀ k₁) (Z:Solution D p ((κ:ℝ)*p)),
      min (componentDistance D Z.u (W p hp κ).u) (componentDistance D Z.v (W p hp κ).v)≤d →
        sameFields Z (W p hp κ) := by
  by_contra! hbad
  have hsel (n:ℕ):=hbad (max P ((n:ℝ)+1)) (le_max_left _ _)
  choose p hp hpn κ Z hδ hne using hsel
  have hpt:Tendsto p atTop atTop:=tendsto_atTop_mono
    (fun n=>(show (n:ℝ)≤(n:ℝ)+1 by linarith).trans ((le_max_right _ _).trans (hpn n))) tendsto_natCast_atTop_atTop
  have hpos (n:ℕ):0<p n:=(show 0<(n:ℝ)+1 by positivity).trans_le ((le_max_right _ _).trans (hpn n))
  obtain ⟨k,hk,j,hj,ht⟩:=(isCompact_Icc:IsCompact (Icc k₀ k₁)).tendsto_subseq'
    (Eventually.of_forall (fun n=>(κ n).property)).frequently
  exact hpath (p∘j) (fun n=>hp (j n)) (hpt.comp hj.tendsto_atTop) (fun n=>hpos (j n)) (κ∘j) k hk ht
    (fun n=>Z (j n)) (fun n=>hne (j n)) (fun n=>hδ (j n))

end PlanarArxiv.BranchSeparation
