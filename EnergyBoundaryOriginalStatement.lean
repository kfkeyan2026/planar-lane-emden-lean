import EnergyBoundaryPhysicalPotential
import EnergyBoundaryEventualSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.EnergyBoundary
open RadialPower.ProjectedLinear
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem original_energy_boundary_average (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n, Solution D (p n) (q n)) {C : ℝ} (hC : 0 < C)
    (hE : ∀ᶠ n in atTop,
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).u x)^(q n+1)) ≤ C ∧
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).v x)^(p n+1)) ≤ C) :
    (∀ε>0, ∀ᶠ n in atTop,
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).v x)^(p n)) ≤ C+ε ∧
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).u x)^(q n)) ≤ C+ε) ∧
    ∀ρ:ℝ,0 < ρ → ∃K:ℝ,0 < K ∧ ∀ᶠ n in atTop,∀ξ:E,
      closedBall ξ ρ ⊆ D.region →
      (0 ≤ (∫θ in -Real.pi..Real.pi,(Z n).u (physicalCircle ξ ρ θ))/(2*Real.pi) ∧
      (∫θ in -Real.pi..Real.pi,(Z n).u (physicalCircle ξ ρ θ))/(2*Real.pi) ≤
        K/(2*p n*q n/(p n+q n))) ∧
      (0 ≤ (∫θ in -Real.pi..Real.pi,(Z n).v (physicalCircle ξ ρ θ))/(2*Real.pi) ∧
      (∫θ in -Real.pi..Real.pi,(Z n).v (physicalCircle ξ ρ θ))/(2*Real.pi) ≤
        K/(2*p n*q n/(p n+q n))) := by
  have hs := actual_eventual_energy_source_limits D p q hpt hqt Z hC hE
  refine ⟨hs,?_⟩
  intro ρ hρ
  obtain ⟨R,_hR,hcircle⟩ := actual_solution_circle_average_bound D hg
  let L := max ((Real.log R-Real.log ρ)/(2*Real.pi)) 0+1
  have hL : 0 < L := by dsimp [L];linarith [le_max_right ((Real.log R-Real.log ρ)/(2*Real.pi)) 0]
  have hk : (Real.log R-Real.log ρ)/(2*Real.pi) ≤ L := by
    dsimp [L];linarith [le_max_left ((Real.log R-Real.log ρ)/(2*Real.pi)) 0]
  refine ⟨L*(C+1),by positivity,?_⟩
  filter_upwards [hs 1 (by norm_num),hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2]
    with n hsn hpn hqn
  intro ξ hball
  have hp : 0 < p n := by linarith
  have hq : 0 < q n := by linarith
  have hP : 0 < 2*p n*q n/(p n+q n) := by positivity
  have hb := hcircle ρ hρ ξ hball (by linarith : 1<p n) (by linarith : 1<q n) (Z n)
  have hmem θ : physicalCircle ξ ρ θ ∈ D.region := by
    apply hball
    simp only [mem_closedBall,dist_eq_norm,physicalCircle_radius ξ hρ.le θ,le_refl]
  have hbound (w f:E→ℝ) (hn : ∀x∈D.region,0≤f x)
      (hw : ∀x∈D.region,0<w x)
      (havg : (∫θ in -Real.pi..Real.pi,w (physicalCircle ξ ρ θ))/(2*Real.pi) ≤
        ((Real.log R-Real.log ρ)/(2*Real.pi))*(∫x in D.region,f x))
      (hsrc : (2*p n*q n/(p n+q n))*(∫x in D.region,f x) ≤ C+1) :
      0 ≤ (∫θ in -Real.pi..Real.pi,w (physicalCircle ξ ρ θ))/(2*Real.pi) ∧
      (∫θ in -Real.pi..Real.pi,w (physicalCircle ξ ρ θ))/(2*Real.pi) ≤
        (L*(C+1))/(2*p n*q n/(p n+q n)) := by
    have hfn : 0 ≤ ∫x in D.region,f x := integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact hn x hx)
    refine ⟨div_nonneg (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      (fun θ _ => (hw _ (hmem θ)).le)) (by positivity),?_⟩
    apply (le_div_iff₀ hP).mpr
    have hh := mul_le_mul_of_nonneg_right
      (havg.trans (mul_le_mul_of_nonneg_right hk hfn)) hP.le
    have hh' := mul_le_mul_of_nonneg_left hsrc hL.le
    nlinarith only [hh,hh']
  exact ⟨hbound (Z n).u (fun x=>((Z n).v x)^(p n))
      (fun x hx=>Real.rpow_nonneg ((Z n).positive_v x hx).le _) (Z n).positive_u hb.1 hsn.1,
    hbound (Z n).v (fun x=>((Z n).u x)^(q n))
      (fun x hx=>Real.rpow_nonneg ((Z n).positive_u x hx).le _) (Z n).positive_v hb.2 hsn.2⟩

theorem harmonic_parameter_tendsto {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => 2*p n*q n/(p n+q n)) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [hp.eventually_ge_atTop (max b 2),
    hq.eventually_ge_atTop (max b 2)] with n hn hm
  have hp2 : 2 ≤ p n := (le_max_right b 2).trans hn
  have hq2 : 2 ≤ q n := (le_max_right b 2).trans hm
  have hb : b ≤ min (p n) (q n) := le_min
    ((le_max_left b 2).trans hn) ((le_max_left b 2).trans hm)
  apply hb.trans
  apply (le_div_iff₀ (by linarith : 0 < p n+q n)).mpr
  rcases le_total (p n) (q n) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p n) (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (by linarith : 0 ≤ q n) (sub_nonneg.mpr h)]

theorem amplitude_product_tendsto_of_lower_bound {P A : ℕ → ℝ} {a : ℝ}
    (hP : Tendsto P atTop atTop) (ha : 0 < a)
    (hA : ∀ᶠ n in atTop,a ≤ A n) :
    Tendsto (fun n => P n*A n) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [hP.eventually_ge_atTop (max (b/a) 0),hA] with n hn hm
  have hPn : 0 ≤ P n := (le_max_right _ _).trans hn
  have hba : b ≤ P n*a := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hn)
  exact hba.trans (mul_le_mul_of_nonneg_left hm hPn)

theorem original_energy_relative_boundary_averages (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n, Solution D (p n) (q n)) {C : ℝ} (hC : 0 < C)
    (hE : ∀ᶠ n in atTop,
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).u x)^(q n+1)) ≤ C ∧
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).v x)^(p n+1)) ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (ξ : ℕ → E)
    (hball : ∀ᶠ n in atTop,closedBall (ξ n) ρ ⊆ D.region)
    (A B : ℕ → ℝ) (hA : ∀n,0 < A n) (hB : ∀n,0 < B n)
    (hamp :
      (Tendsto (fun n => (2*p n*q n/(p n+q n))*A n) atTop atTop ∧
       Tendsto (fun n => (2*p n*q n/(p n+q n))*B n) atTop atTop) ∨
      (∃a b:ℝ,0 < a ∧ 0 < b ∧ (∀ᶠ n in atTop,a ≤ A n) ∧
        (∀ᶠ n in atTop,b ≤ B n))) :
    Tendsto (fun n => ((∫θ in -Real.pi..Real.pi,
      (Z n).u (physicalCircle (ξ n) ρ θ))/(2*Real.pi))/A n) atTop (𝓝 0) ∧
    Tendsto (fun n => ((∫θ in -Real.pi..Real.pi,
      (Z n).v (physicalCircle (ξ n) ρ θ))/(2*Real.pi))/B n) atTop (𝓝 0) := by
  have hpab :
      Tendsto (fun n => (2*p n*q n/(p n+q n))*A n) atTop atTop ∧
      Tendsto (fun n => (2*p n*q n/(p n+q n))*B n) atTop atTop := by
    rcases hamp with h|⟨a,b,ha,hb,haA,hbB⟩
    · exact h
    · have hP := harmonic_parameter_tendsto hpt hqt
      exact ⟨amplitude_product_tendsto_of_lower_bound hP ha haA,
        amplitude_product_tendsto_of_lower_bound hP hb hbB⟩
  obtain ⟨K,_hK,hK⟩ := (original_energy_boundary_average D hg p q hpt hqt Z hC hE).2 ρ hρ
  have hh := hK.and hball
  exact ⟨relative_average_tendsto_zero hA
      (hh.mono fun n hn => (hn.1 (ξ n) hn.2).1.1)
      (hh.mono fun n hn => (hn.1 (ξ n) hn.2).1.2) hpab.1,
    relative_average_tendsto_zero hB
      (hh.mono fun n hn => (hn.1 (ξ n) hn.2).2.1)
      (hh.mono fun n hn => (hn.1 (ξ n) hn.2).2.2) hpab.2⟩

end PlanarPDE.EnergyBoundary
