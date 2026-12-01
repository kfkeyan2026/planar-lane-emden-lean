import PaperMulticoreEnergyBounds
import PaperMulticorePeakDensity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The already proved original-domain comparable-exponent peak bound
applies to the whole given sequence after a finite prefix. -/
theorem comparable_sequence_peaks_bounded (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hp : ∀n,0<p n) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) :
    ∃C>0,∀ᶠn in atTop,peak D (Z n).u≤C ∧ peak D (Z n).v≤C := by
  let K := max 1 (max k₁ k₀⁻¹)
  obtain ⟨C,hC,hBound⟩ := KS.original_comparable_peak_bound D hg hconn (show 1≤K from le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hn hm
  have hq : 0<q n := by linarith
  have hlo := (le_div_iff₀ (hp n)).mp (hratio n).1
  have hup := (div_le_iff₀ (hp n)).mp (hratio n).2
  apply hBound _ _ hn hm _ _ (Z n)
  · have hh := mul_le_mul_of_nonneg_left hlo (inv_pos.mpr hk₀).le
    have he : k₀⁻¹*(k₀*p n)=p n := by field_simp [hk₀.ne']
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((le_max_right k₁ k₀⁻¹).trans (le_max_right 1 _)) hq.le)
  · exact hup.trans (mul_le_mul_of_nonneg_right
      ((le_max_left k₁ k₀⁻¹).trans (le_max_right 1 _)) (hp n).le)

/-- A diverging actual peak source density prevents the local peak height
from approaching zero; any fixed height below one is eventually exceeded. -/
theorem peak_lower_of_density_divergence {p N : ℕ→ℝ}
    (hp : ∀n,0<p n) (hpt : Tendsto p atTop atTop) (hN : ∀n,0≤N n)
    (hdiv : Tendsto (fun n=>p n*(N n)^(p n)) atTop atTop)
    {b : ℝ} (hb : 0<b) (hb1 : b<1) :
    ∀ᶠn in atTop,b<N n := by
  have ht := exponent_mul_small_power_tendsto_zero hpt hb hb1
  filter_upwards [hdiv.eventually_gt_atTop 1,ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
  by_contra hx
  have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hN n) (not_lt.mp hx) (hp n).le) (hp n).le
  linarith

/-- Peak localization from a positive peak floor and the proved exterior
smallness. This applies to every chosen local maximum, not just one
specially selected subsequence of maximizing points. -/
theorem locations_tendsto_of_exterior_smallness {K : Set Plane} (hK : IsCompact K)
    {a : Plane} (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈K) (w : ℕ→Plane→ℝ)
    {c : ℝ} (hc : 0<c) (hfloor : ∀ᶠn in atTop,c≤w n (ξ n))
    (haway : ∀S : Set Plane,IsCompact S→S⊆K→a∉S→
      ∀ε>0,∀ᶠn in atTop,∀x∈S,|w n x|<ε) :
    Tendsto ξ atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S := K∩(ball a ε)ᶜ
  have hS : IsCompact S := hK.inter_right isOpen_ball.isClosed_compl
  have haS : a∉S := fun h=>h.2 (mem_ball_self hε)
  have hsmall := haway S hS inter_subset_left haS c hc
  filter_upwards [hsmall,hfloor] with n hn hm
  by_contra hbad
  have hx : ξ n∈S := ⟨hξ n,fun h=>hbad (mem_ball.mp h)⟩
  have hh := hn (ξ n) hx
  exact (not_lt_of_ge (hm.trans (le_abs_self _))) hh

end PlanarArxiv.Multicore
