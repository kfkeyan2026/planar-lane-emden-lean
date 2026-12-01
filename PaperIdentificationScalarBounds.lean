import PaperIdentificationExponentialScale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem MulticoreEntry.fixed_ratio_scalar_limits {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁) (hk:0<κ)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) {a:closure D.region} (ha:a∈F) :
    Tendsto (peakA Z (ξ a)) atTop (𝓝 (Real.exp (1/(1+κ)))) ∧
    Tendsto (peakB Z (ξ a)) atTop (𝓝 (Real.exp (κ/(1+κ)))) ∧
    Tendsto (fun n=>Real.log (1/peakScale Z (ξ a) n)/p n) atTop (𝓝 (κ/(2*(1+κ)))) := by
  have h1:1+κ≠0:=by positivity
  have ht1:=(tendsto_const_nhds (x:=(1:ℝ))).div (tendsto_const_nhds.add hκ) h1
  have ht2:=hκ.div (tendsto_const_nhds.add hκ) h1
  have ht3:=hκ.div ((tendsto_const_nhds.add hκ).const_mul 2) (by positivity : 2*(1+κ)≠0)
  have hA:=(continuous_fst.tendsto (0,0,0)).comp (H.scalar a ha)
  have hB:=((continuous_fst.comp continuous_snd).tendsto (0,0,0)).comp (H.scalar a ha)
  have hL:=((continuous_snd.comp continuous_snd).tendsto (0,0,0)).comp (H.scalar a ha)
  refine ⟨?_,?_,?_⟩
  · simpa only [Function.comp_apply,Pi.div_apply,peakScalarErrors,Prod.fst,sub_add_cancel,zero_add] using
      hA.add (Real.continuous_exp.continuousAt.tendsto.comp ht1)
  · simpa only [Function.comp_apply,Pi.div_apply,peakScalarErrors,Prod.fst,Prod.snd,sub_add_cancel,zero_add] using
      hB.add (Real.continuous_exp.continuousAt.tendsto.comp ht2)
  · simpa only [Function.comp_apply,Pi.div_apply,peakScalarErrors,Prod.snd,sub_add_cancel,zero_add] using hL.add ht3

theorem MulticoreEntry.all_amplitudes_bounded {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁) (hk:0<κ)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) :
    ∃c>0,∃C>0,∀ᶠn in atTop,∀a∈F,
      c≤peakA Z (ξ a) n ∧ peakA Z (ξ a) n≤C ∧
      c≤peakB Z (ξ a) n ∧ peakB Z (ξ a) n≤C := by
  classical
  let a₀:=Real.exp (1/(1+κ))
  let b₀:=Real.exp (κ/(1+κ))
  have ha₀:0<a₀:=Real.exp_pos _
  have hb₀:0<b₀:=Real.exp_pos _
  refine ⟨min (a₀/2) (b₀/2),by positivity,2*(a₀+b₀),by positivity,?_⟩
  have hh:∀a:{a // a∈F},∀ᶠn in atTop,
      a₀/2≤peakA Z (ξ a) n ∧ peakA Z (ξ a) n≤2*a₀ ∧
      b₀/2≤peakB Z (ξ a) n ∧ peakB Z (ξ a) n≤2*b₀:=by
    intro a
    have ht:=H.fixed_ratio_scalar_limits hk hκ a.property
    filter_upwards [ht.1.eventually (lt_mem_nhds (show a₀/2<a₀ by linarith)),
      ht.1.eventually (gt_mem_nhds (show a₀<2*a₀ by linarith)),
      ht.2.1.eventually (lt_mem_nhds (show b₀/2<b₀ by linarith)),
      ht.2.1.eventually (gt_mem_nhds (show b₀<2*b₀ by linarith))] with n h1 h2 h3 h4
    exact ⟨h1.le,h2.le,h3.le,h4.le⟩
  filter_upwards [Filter.eventually_all.mpr hh] with n hn a ha
  obtain ⟨h1,h2,h3,h4⟩:=hn ⟨a,ha⟩
  exact ⟨(min_le_left _ _).trans h1,by linarith,(min_le_right _ _).trans h3,by linarith⟩

theorem MulticoreEntry.all_log_scales_linear {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁) (hp:Tendsto p atTop atTop) (hk:0<κ)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) :
    ∃C>0,∀ᶠn in atTop,∀a∈F,|Real.log (1/peakScale Z (ξ a) n)|≤C*p n := by
  classical
  let lam:=κ/(2*(1+κ))
  have hlam:0<lam:=by dsimp [lam]; positivity
  refine ⟨lam+1,by positivity,?_⟩
  have hh:∀a:{a // a∈F},∀ᶠn in atTop,|Real.log (1/peakScale Z (ξ a) n)/p n|≤lam+1:=by
    intro a
    have ht:=(H.fixed_ratio_scalar_limits hk hκ a.property).2.2
    filter_upwards [ht.eventually (lt_mem_nhds (show -1<lam by linarith)),
      ht.eventually (gt_mem_nhds (show lam<lam+1 by linarith))] with n h1 h2
    exact abs_le.mpr ⟨by linarith,h2.le⟩
  filter_upwards [Filter.eventually_all.mpr hh,hp.eventually_gt_atTop 0] with n hn hpn a ha
  have hb:=hn ⟨a,ha⟩
  rw [abs_div,abs_of_pos hpn] at hb
  exact (div_le_iff₀ hpn).mp hb

end PlanarArxiv.Multicore
