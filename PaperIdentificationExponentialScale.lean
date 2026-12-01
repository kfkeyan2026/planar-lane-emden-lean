import PaperMulticoreEntryData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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

theorem exponential_scale_of_log_limit {p δ : ℕ→ℝ} {lam γ:ℝ}
    (hp:Tendsto p atTop atTop) (hδ:∀ᶠn in atTop,0<δ n)
    (hlam:0<lam) (hγ:0<γ)
    (hL:Tendsto (fun n=>Real.log (1/δ n)/p n) atTop (𝓝 lam)) :
    ∀ᶠn in atTop,(δ n)^γ≤Real.exp (-(lam*γ/2)*p n) := by
  filter_upwards [hδ,hp.eventually_gt_atTop 0,hL.eventually (lt_mem_nhds (show lam/2<lam by linarith))]
    with n hd hn hlog
  have hl:lam/2*p n≤Real.log (1/δ n):=(le_div_iff₀ hn).mp hlog.le
  rw [one_div,Real.log_inv] at hl
  rw [Real.rpow_def_of_pos hd]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hl hγ.le]

theorem polynomial_times_scale_tendsto_zero {p δ:ℕ→ℝ} {c γ:ℝ}
    (hp:Tendsto p atTop atTop) (hc:0<c)
    (hδ:∀ᶠn in atTop,0≤δ n)
    (hbound:∀ᶠn in atTop,(δ n)^γ≤Real.exp (-c*p n)) (d:ℝ) :
    Tendsto (fun n=>(p n)^d*(δ n)^γ) atTop (𝓝 0) := by
  have h0:∀ᶠn in atTop,0≤(p n)^d*(δ n)^γ:=by
    filter_upwards [hδ,hp.eventually_ge_atTop 0] with n hn hpn
    exact mul_nonneg (Real.rpow_nonneg hpn _) (Real.rpow_nonneg hn _)
  apply squeeze_zero' h0
  · filter_upwards [hbound,hp.eventually_ge_atTop 0] with n hn hpn
    exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hpn _)
  · exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d c hc).comp hp

/-- A positive power of every true core scale is exponentially small,
with the same rate and eventual index for all the finitely many cores. -/
theorem MulticoreEntry.all_scales_exponentially_small {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ γ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:Tendsto p atTop atTop) (hk:0<κ)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) (hγ:0<γ) :
    ∃c>0,∀ᶠn in atTop,∀a∈F,(peakScale Z (ξ a) n)^γ≤Real.exp (-c*p n) := by
  classical
  let lam:=κ/(2*(1+κ))
  have hlam:0<lam:=by dsimp [lam]; positivity
  refine ⟨lam*γ/2,by positivity,?_⟩
  have hratio:Tendsto (fun n=>(q n/p n)/(2*(1+q n/p n))) atTop (𝓝 lam):=
    hκ.div ((tendsto_const_nhds.add hκ).const_mul 2) (by positivity)
  have hh:∀a:{a // a∈F},∀ᶠn in atTop,
      (peakScale Z (ξ a) n)^γ≤Real.exp (-(lam*γ/2)*p n) := by
    intro a
    have he:=((continuous_snd.comp continuous_snd).tendsto (0,0,0)).comp (H.scalar a a.property)
    have hL:Tendsto (fun n=>Real.log (1/peakScale Z (ξ a) n)/p n) atTop (𝓝 lam):=by
      simpa only [Function.comp_apply,peakScalarErrors,Prod.snd,sub_add_cancel,zero_add] using he.add hratio
    exact exponential_scale_of_log_limit hp ((H.normalization a a.property).mono
      (fun _ hn=>hn.2.2.1)) hlam hγ hL
  filter_upwards [Filter.eventually_all.mpr hh] with n hn a ha
  exact hn ⟨a,ha⟩

end PlanarArxiv.Multicore
