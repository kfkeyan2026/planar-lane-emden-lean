import PaperMulticoreActualComparison
import PaperMulticoreSmallPower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The actual normalization parameters lie in a fixed compact subset
of the positive quadrant. The bounds are derived from the actual KS
peak bound and the normalized center estimate. -/
theorem actual_normalization_compact_parameters (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a : Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a : Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a : Plane) R) (ξ n)) :
    let B := fun n=>(Z n).v (ξ n)
    let amp := fun n=>(q n/p n)^(1/(q n+1))*(B n)^((p n+1)/(q n+1))
    ∃ c M : ℝ, 0<c ∧ 0<M ∧ ∀ᶠ n in atTop,
      c≤amp n ∧ amp n≤M ∧ (1:ℝ)/2≤B n ∧ B n≤M := by
  let B := fun n=>(Z n).v (ξ n)
  let amp := fun n=>(q n/p n)^(1/(q n+1))*(B n)^((p n+1)/(q n+1))
  have hBp n : 0<B n := (Z n).positive_v (ξ n) (hball (hξ n))
  have hAp n : 0<amp n := mul_pos (Real.rpow_pos_of_pos (div_pos (hq n) (hp n)) _)
    (Real.rpow_pos_of_pos (hBp n) _)
  obtain ⟨M,hM,hpeak⟩ := comparable_sequence_peaks_bounded D hg hconn p q hp hpt hqt Z hk₀ hratio
  obtain ⟨C,hC,hcenter⟩ := actual_v_peak_normalized_comparison D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hdiv := actual_v_peak_density_diverges D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hfloor := peak_lower_of_density_divergence hp hpt (fun n=>(hBp n).le) hdiv
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
  let c := min 1 k₀*((1:ℝ)/2)^(max 1 k₀⁻¹)
  have hc : 0<c := mul_pos (lt_min zero_lt_one hk₀) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c,2*M,hc,by positivity,?_⟩
  filter_upwards [hpeak,hcenter,hfloor,hqt.eventually_ge_atTop (2*C)] with n hn hcen hfl hqC
  have hlow := normalization_amplitude_lower (hp n) (hq n) hfl.le hk₀ (hratio n)
  have hbound : C/q n≤1/2 := (div_le_iff₀ (hq n)).mpr (by linarith)
  have hcen' : -C≤q n*((Z n).u (ξ n)/amp n-1) := (abs_le.mp hcen.2).1
  have hfrac : -(C/q n)≤(Z n).u (ξ n)/amp n-1 := by
    rw [←neg_div]
    exact (div_le_iff₀ (hq n)).mpr (by nlinarith only [hcen'])
  have hhalf : (1:ℝ)/2≤(Z n).u (ξ n)/amp n := by linarith
  have hAup : amp n≤2*(Z n).u (ξ n) := by
    have hh := (le_div_iff₀ (hAp n)).mp hhalf
    linarith
  have hxu := le_peak D (Z n).continuous_u (subset_closure (hball (hξ n)))
  have hxv := le_peak D (Z n).continuous_v (subset_closure (hball (hξ n)))
  exact ⟨hlow,hAup.trans (by nlinarith [hxu.trans hn.1]),hfl.le,
    (hxv.trans hn.2).trans (by linarith)⟩

/-- A common further subsequence has positive limiting amplitudes and
an exponent ratio in the same original compact interval. -/
theorem positive_parameter_subsequence {A B κ : ℕ → ℝ} {c M k₀ k₁ : ℝ}
    (hc : 0<c) (hk₀ : 0<k₀)
    (hb : ∀ᶠ n in atTop,c≤A n ∧ A n≤M ∧ (1:ℝ)/2≤B n ∧ B n≤M)
    (hκ : ∀ n,κ n∈Icc k₀ k₁) :
    ∃ A₀ B₀ κ₀ : ℝ, 0<A₀ ∧ 0<B₀ ∧ κ₀∈Icc k₀ k₁ ∧ 0<κ₀ ∧
      ∃ j : ℕ → ℕ,StrictMono j ∧ Tendsto (A∘j) atTop (𝓝 A₀) ∧
        Tendsto (B∘j) atTop (𝓝 B₀) ∧ Tendsto (κ∘j) atTop (𝓝 κ₀) := by
  have hmem : ∀ᶠ n in atTop,(A n,B n,κ n)∈Icc c M ×ˢ (Icc (1/2:ℝ) M ×ˢ Icc k₀ k₁) := by
    filter_upwards [hb] with n hn
    exact ⟨⟨hn.1,hn.2.1⟩,⟨hn.2.2.1,hn.2.2.2⟩,hκ n⟩
  obtain ⟨x,hx,j,hj,hjlim⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq' hmem.frequently
  have hlim : Tendsto (fun n => (A (j n),B (j n),κ (j n))) atTop (𝓝 x) := hjlim
  have h1 : Tendsto (A∘j) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hlim
  have h2 : Tendsto (B∘j) atTop (𝓝 x.2.1) :=
    ((show Continuous (fun z : ℝ×ℝ×ℝ => z.2.1) by fun_prop).tendsto x).comp hlim
  have h3 : Tendsto (κ∘j) atTop (𝓝 x.2.2) :=
    ((show Continuous (fun z : ℝ×ℝ×ℝ => z.2.2) by fun_prop).tendsto x).comp hlim
  exact ⟨x.1,x.2.1,x.2.2,hc.trans_le hx.1.1,
    (by linarith [hx.2.1.1]),hx.2.2,hk₀.trans_le hx.2.2.1,j,hj,
    h1,h2,h3⟩

end PlanarArxiv.Multicore
