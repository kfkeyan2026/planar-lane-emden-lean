import PaperMulticoreActualPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The literal normalization amplitude is uniformly bounded from the
true peak bound and the compact positive ratio interval alone. -/
theorem normalization_amplitude_bound {p q N M k₀ k₁ : ℝ}
    (hp : 0<p) (hq : 0<q) (hN : 0<N) (hNM : N≤M)
    (hk₀ : 0<k₀) (hratio : q/p∈Icc k₀ k₁) :
    (q/p)^(1/(q+1))*N^((p+1)/(q+1))≤
      max 1 k₁*(max 1 M)^(max 1 k₀⁻¹) := by
  have hqp : 0<q/p := div_pos hq hp
  have hq1 : 0<q+1 := by linarith
  have he0 : 0≤(p+1)/(q+1) := by positivity
  have he1 : 1/(q+1)≤1 := (div_le_one hq1).mpr (by linarith)
  have he : (p+1)/(q+1) ≤ max 1 k₀⁻¹ := by
    apply (div_le_iff₀ hq1).mpr
    have hlo := (le_div_iff₀ hp).mp hratio.1
    have hinv := mul_le_mul_of_nonneg_left hlo (inv_pos.mpr hk₀).le
    have hid : k₀⁻¹*(k₀*p)=p := by field_simp [hk₀.ne']
    rw [hid] at hinv
    have hqB := mul_le_mul_of_nonneg_right (le_max_right 1 k₀⁻¹) hq.le
    nlinarith [le_max_left (1:ℝ) k₀⁻¹]
  have hfirst : (q/p)^(1/(q+1)) ≤ max 1 k₁ := by
    calc
      _ ≤ (max 1 k₁)^(1/(q+1)) := Real.rpow_le_rpow hqp.le
        (hratio.2.trans (le_max_right _ _)) (by positivity)
      _ ≤ (max 1 k₁)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) he1
      _ = _ := Real.rpow_one _
  have hsecond : N^((p+1)/(q+1))≤(max 1 M)^(max 1 k₀⁻¹) := by
    calc
      _ ≤ (max 1 M)^((p+1)/(q+1)) := Real.rpow_le_rpow hN.le
        (hNM.trans (le_max_right _ _)) he0
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) he
  exact mul_le_mul hfirst hsecond (Real.rpow_nonneg hN.le _) (by positivity)

/-- A diverging actual source density forces the exact normalized radius
to zero. This precedes, and does not assume, any local profile. -/
theorem normalization_scale_tendsto_zero {p q N : ℕ→ℝ}
    (hp : ∀n,0<p n) (hq : ∀n,0<q n) (hN : ∀n,0<N n)
    {k₀ k₁ M : ℝ} (hk₀ : 0<k₀) (hratio : ∀n,q n/p n∈Icc k₀ k₁)
    (hNM : ∀ᶠn in atTop,N n≤M)
    (hdiv : Tendsto (fun n=>p n*(N n)^(p n)) atTop atTop) :
    Tendsto (fun n=>Real.sqrt (((q n/p n)^(1/(q n+1))*
      (N n)^((p n+1)/(q n+1)))/(q n*(N n)^(p n)))) atTop (𝓝 0) := by
  let C := max 1 k₁*(max 1 M)^(max 1 k₀⁻¹)
  have hC : 0<C := by dsimp [C]; positivity
  have hb : ∀ᶠn in atTop,
      ((q n/p n)^(1/(q n+1))*(N n)^((p n+1)/(q n+1)))/(q n*(N n)^(p n))
        ≤(C/k₀)/(p n*(N n)^(p n)) := by
    filter_upwards [hNM] with n hn
    have hpn := hp n
    have hqn := hq n
    have hNn := hN n
    have hlow := (le_div_iff₀ (hp n)).mp (hratio n).1
    have hpw := Real.rpow_pos_of_pos (hN n) (p n)
    calc
      _ ≤ C/(q n*(N n)^(p n)) := div_le_div_of_nonneg_right
        (normalization_amplitude_bound (hp n) (hq n) (hN n) hn hk₀ (hratio n)) (by positivity)
      _ ≤ C/(k₀*p n*(N n)^(p n)) := div_le_div_of_nonneg_left hC.le
        (by positivity) (mul_le_mul_of_nonneg_right hlow hpw.le)
      _ = _ := by ring
  have hz : Tendsto (fun n=>((q n/p n)^(1/(q n+1))*
      (N n)^((p n+1)/(q n+1)))/(q n*(N n)^(p n))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n=>by
      have hpn := hp n
      have hqn := hq n
      have hNn := hN n
      positivity) hb
    exact hdiv.const_div_atTop (C/k₀)
  simpa using hz.sqrt

/-- The exact scales in the original multicore normalization shrink for
every choice of true local v maximizers at the given energy atoms. -/
theorem actual_v_peak_scale (D : Domain)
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
    let δ := fun n=>Real.sqrt (amp n/(q n*(B n)^(p n)))
    Tendsto δ atTop (𝓝 0) ∧
      ∀n,0<amp n ∧ 0<δ n ∧ (δ n)^2*q n*(B n)^(p n)/amp n=1 ∧
        (δ n)^2*p n*(amp n)^(q n)/B n=1 := by
  dsimp only
  have hpos n := (Z n).positive_v (ξ n) (hball (hξ n))
  have hdiv := actual_v_peak_density_diverges D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  obtain ⟨M,_hM,hm⟩ := comparable_sequence_peaks_bounded D hg hconn p q hp hpt hqt Z hk₀ hratio
  refine ⟨normalization_scale_tendsto_zero (M:=M) hp hq hpos hk₀ hratio ?_ hdiv,?_⟩
  · exact hm.mono fun n hn=>(le_peak D (Z n).continuous_v (subset_closure (hball (hξ n)))).trans hn.2
  · intro n
    exact core_prefactors (hp n) (hq n) (hpos n)

end PlanarArxiv.Multicore
