import PaperClassicalPotential
import EnergyBoundaryOriginalStatement
import PDEEnergyActualBounds
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Regularity
open PlanarPDE PlanarPDE.EnergyBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The radius and circle constant are chosen from the domain before all
exponents, centers and solutions. The true PDE potential supplies the estimate. -/
theorem actual_solution_circle_average_bound (D : PlanarPDE.Domain)
    :
    ∃R:ℝ,1 ≤ R ∧ ∀ρ:ℝ,0 < ρ → ∀ξ:E,
      closedBall ξ ρ ⊆ D.region → ∀{p q:ℝ},1 < p → 1 < q →
      ∀Z:PlanarPDE.Solution D p q,
      ((∫θ in -Real.pi..Real.pi,Z.u (physicalCircle ξ ρ θ))/(2*Real.pi)) ≤
        ((Real.log R-Real.log ρ)/(2*Real.pi))*(∫y in D.region,(Z.v y)^p) ∧
      ((∫θ in -Real.pi..Real.pi,Z.v (physicalCircle ξ ρ θ))/(2*Real.pi)) ≤
        ((Real.log R-Real.log ρ)/(2*Real.pi))*(∫y in D.region,(Z.u y)^q) := by
  let R := Metric.diam (closure D.region)+1
  have hR : 1 ≤ R := by dsimp [R];linarith [Metric.diam_nonneg (s:=closure D.region)]
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hd : ∀x∈closure D.region,∀y∈D.region,‖x-y‖ ≤ R := by
    intro x hx y hy
    have hh := Metric.dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)
    rw [dist_eq_norm] at hh
    exact hh.trans (by dsimp [R];linarith)
  refine ⟨R,hR,?_⟩
  intro ρ hρ ξ hball p q hp hq Z
  have hb := D.compact.isBounded.subset subset_closure
  have hu : ContDiffOn ℝ 2 Z.u D.region := fun x hx=>(Z.smooth_u x hx).contDiffWithinAt
  have hv : ContDiffOn ℝ 2 Z.v D.region := fun x hx=>(Z.smooth_v x hx).contDiffWithinAt
  have hvc : ContinuousOn (fun y=>(Z.v y)^p) (closure D.region) :=
    Z.continuous_v.rpow_const (fun _ _=>Or.inr (by linarith))
  have huc : ContinuousOn (fun y=>(Z.u y)^q) (closure D.region) :=
    Z.continuous_u.rpow_const (fun _ _=>Or.inr (by linarith))
  have hvn : ∀y∈D.region,0 ≤ (Z.v y)^p :=
    fun y hy=>Real.rpow_nonneg (Z.positive_v y hy).le _
  have hun : ∀y∈D.region,0 ≤ (Z.u y)^q :=
    fun y hy=>Real.rpow_nonneg (Z.positive_u y hy).le _
  have hpu := classical_dirichlet_le_logarithmic_potential D.isOpen hb hRp hd
    hvc hvn ((hv.of_le (by norm_num)).rpow_const_of_ne (fun y hy=>(Z.positive_v y hy).ne')) hu Z.equation_u Z.continuous_u Z.boundary_u
  have hpv := classical_dirichlet_le_logarithmic_potential D.isOpen hb hRp hd
    huc hun ((hu.of_le (by norm_num)).rpow_const_of_ne (fun y hy=>(Z.positive_u y hy).ne')) hv Z.equation_v Z.continuous_v Z.boundary_v
  exact ⟨physical_potential_circle_average_bound D.isOpen (hvc.mono subset_closure)
      ((hvc.integrableOn_compact D.compact).mono_set subset_closure) hvn Z.continuous_u
      hR hρ ξ (hball.trans subset_closure) hd (fun x hx=>(hpu x hx).2),
    physical_potential_circle_average_bound D.isOpen (huc.mono subset_closure)
      ((huc.integrableOn_compact D.compact).mono_set subset_closure) hun Z.continuous_v
      hR hρ ξ (hball.trans subset_closure) hd (fun x hx=>(hpv x hx).2)⟩

theorem energy_boundary_average (D : Domain)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n, Solution D (p n) (q n)) {C : ℝ}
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
  obtain ⟨n, hpn, hqn, hcap⟩ := ((hpt.eventually_ge_atTop 2).and
    ((hqt.eventually_ge_atTop 2).and hE)).exists
  have hC : 0<C := lt_of_lt_of_le (mul_pos
    (by
      have hp : 0<p n := by linarith
      have hq : 0<q n := by linarith
      positivity)
    (EnergyGrowth.positive_domain_power_integral D (by linarith : 0<q n+1)
      (Z n).continuous_u (Z n).positive_u)) hcap.1
  have hs := actual_eventual_energy_source_limits D p q hpt hqt Z hC hE
  refine ⟨hs,?_⟩
  intro ρ hρ
  obtain ⟨R,_hR,hcircle⟩ := actual_solution_circle_average_bound D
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

theorem energy_relative_boundary_averages (D : Domain)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n, Solution D (p n) (q n)) {C : ℝ}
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
  obtain ⟨K,_hK,hK⟩ := (energy_boundary_average D p q hpt hqt Z hE).2 ρ hρ
  have hh := hK.and hball
  exact ⟨relative_average_tendsto_zero hA
      (hh.mono fun n hn => (hn.1 (ξ n) hn.2).1.1)
      (hh.mono fun n hn => (hn.1 (ξ n) hn.2).1.2) hpab.1,
    relative_average_tendsto_zero hB
      (hh.mono fun n hn => (hn.1 (ξ n) hn.2).2.1)
      (hh.mono fun n hn => (hn.1 (ξ n) hn.2).2.2) hpab.2⟩

end PlanarArxiv.Regularity
