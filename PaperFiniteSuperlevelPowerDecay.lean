import PaperFiniteSuperlevelCondition
import PaperFiniteSuperlevelEnergyRelative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- The literal strict-superlevel condition gives small power densities
even after any nonnegative normalization growing at most linearly in the
same source exponent. -/
theorem finite_superlevel_scaled_source_decay {Ω:Set E} {S:Finset E} {w:ℕ→E→ℝ}
    (hfinite:FiniteSuperlevelBelowOne Ω S w) {M:ℝ}
    (hM:∀n,∀x∈Ω,w n x≤M) (hw:∀n,∀x∈Ω,0≤w n x)
    (p s:ℕ→ℝ) (hpt:Tendsto p atTop atTop) {C:ℝ} (_hC:0<C)
    (hs:∀ᶠn in atTop,0 ≤ s n ∧ s n≤C*p n)
    {K:Set E} (hK:IsCompact K) (hKS:K⊆closure Ω\(S:Set E)) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K∩Ω,|s n*(w n x)^(p n)|<ε := by
  obtain ⟨b,hb,hb1,hbelow⟩:=finite_superlevel_uniform_below_one hfinite hM hK hKS
  have hdec: Tendsto (fun n=>C*(p n*b^(p n))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (exponent_mul_small_power_tendsto_zero hpt hb hb1).const_mul C
  intro ε hε
  filter_upwards [hbelow,hs,hpt.eventually_ge_atTop 0,hdec.eventually (gt_mem_nhds hε)]
    with n hn hsn hpn hdn x hx
  rw [abs_of_nonneg (mul_nonneg hsn.1 (Real.rpow_nonneg (hw n x hx.2) _))]
  calc
    _ ≤ s n*b^(p n):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hw n x hx.2) (hn x hx) hpn) hsn.1
    _≤(C*p n)*b^(p n):=mul_le_mul_of_nonneg_right hsn.2 (Real.rpow_nonneg hb.le _)
    _=C*(p n*b^(p n)):=by ring
    _<ε:=hdn

theorem finite_superlevel_source_decay {Ω:Set E} {S:Finset E} {w:ℕ→E→ℝ}
    (hfinite:FiniteSuperlevelBelowOne Ω S w) {M:ℝ}
    (hM:∀n,∀x∈Ω,w n x≤M) (hw:∀n,∀x∈Ω,0≤w n x)
    (p:ℕ→ℝ) (hpt:Tendsto p atTop atTop)
    {K:Set E} (hK:IsCompact K) (hKS:K⊆closure Ω\(S:Set E)) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K∩Ω,|(w n x)^(p n)|<ε := by
  have hs:∀ᶠn in atTop,0≤(1:ℝ) ∧ (1:ℝ)≤1*p n:=by
    filter_upwards [hpt.eventually_ge_atTop 1] with n hn
    exact ⟨zero_le_one,by simpa only [one_mul] using hn⟩
  simpa only [one_mul] using finite_superlevel_scaled_source_decay hfinite hM hw p (fun _=>1)
    hpt zero_lt_one hs hK hKS

end PlanarArxiv.Concentration
