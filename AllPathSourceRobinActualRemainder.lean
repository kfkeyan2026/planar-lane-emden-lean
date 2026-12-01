import AllPathSourceRobinActualStrip
import AllPathSourceRobinActualMass
import AllPathSourceRobinPowerDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open CommonConcentration LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem actual_path_energy_tendsto_zero {I : Type*} {l : Filter I}
    {p q E : I → ℝ} (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop)
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*E n)
      l (𝓝 (8*Real.pi*Real.exp 1))) : Tendsto E l (𝓝 0) := by
  have hr := energy_sigma_ratio_limit hp hq hpt hqt hEt
  have hs := GreenQuotient.exponent_sigma_tendsto_zero hpt hqt
  have ht := hr.mul hs
  simp only [mul_zero] at ht
  apply ht.congr
  intro n
  exact div_mul_cancel₀ (E n) (GreenQuotient.exponent_sigma_bounds (hp n) (hq n)).1.ne'

/-- A single domain-selected interior cutoff leaves both true nonlinear
source probabilities with a residual tending to zero in L-infinity.
Only the global Pohozaev/flux product estimate remains a transparent
analytic input; strip values, mass comparison, and decay are all derived. -/
theorem actual_normalized_source_remainders (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃ χ : Plane → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D.region ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ p q : ℕ → ℝ, ∀ _hp : ∀ n, 2 ≤ p n, ∀ _hq : ∀ n, 2 ≤ q n,
      Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀ n, Solution D (p n) (q n),
      Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
        atTop (𝓝 (8*Real.pi*Real.exp 1)) →
      ∀ C₀ : ℝ, 0 < C₀ →
      (∀ᶠ n in atTop, (1/(p n+1)+1/(q n+1))*solutionEnergy (Z n) ≤
        C₀*(∫ x in D.region,((Z n).v x)^(p n))*(∫ x in D.region,((Z n).u x)^(q n))) →
      ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ Tendsto M atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ x ∈ D.region,
          |(1-χ x)*((Z n).v x)^(p n)/(∫ y in D.region,((Z n).v y)^(p n))| ≤ M n ∧
          |(1-χ x)*((Z n).u x)^(q n)/(∫ y in D.region,((Z n).u y)^(q n))| ≤ M n := by
  obtain ⟨ε,C,_hε,hC,χ,hχ,hcompact,hsupport,hvalues,_hK,hone,hstrip⟩ :=
    actual_boundary_strip_source_data D hg
  let K := closure D.region ∩ {x | infDist x (frontier D.region) ≤ ε}
  refine ⟨χ,hχ,hcompact,hsupport,hvalues,?_⟩
  intro p q hp hq hpt hqt Z hEt C₀ hC₀ hproduct
  let E := fun n => solutionEnergy (Z n)
  let α := fun n => ∫ x in D.region,((Z n).v x)^(p n)
  let β := fun n => ∫ x in D.region,((Z n).u x)^(q n)
  have hE (n : ℕ) : 0 < E n :=
    (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have hEzero : Tendsto E atTop (𝓝 0) := actual_path_energy_tendsto_zero hp hq hpt hqt hEt
  obtain ⟨c,hc,hmass⟩ := actual_source_mass_comparison_of_product D hg
    p q hp hq hpt hqt Z hEt hC₀ hproduct
  have hV : ∀ᶠ n in atTop, ∀ x ∈ D.region, x ∈ K → (Z n).v x ≤ (2*C)*E n := by
    filter_upwards [hmass] with n hn x _hx hxK
    have hb := (hstrip (p n) (q n) (hp n) (hq n) (Z n) x hxK).2
    calc
      (Z n).v x ≤ |(Z n).v x| := le_abs_self _
      _ ≤ C*β n := hb
      _ ≤ C*(2*E n) := mul_le_mul_of_nonneg_left hn.2.2.2 hC.le
      _ = _ := by ring
  have hU : ∀ᶠ n in atTop, ∀ x ∈ D.region, x ∈ K → (Z n).u x ≤ (2*C)*E n := by
    filter_upwards [hmass] with n hn x _hx hxK
    have hb := (hstrip (p n) (q n) (hp n) (hq n) (Z n) x hxK).1
    calc
      (Z n).u x ≤ |(Z n).u x| := le_abs_self _
      _ ≤ C*α n := hb
      _ ≤ C*(2*E n) := mul_le_mul_of_nonneg_left hn.2.2.1 hC.le
      _ = _ := by ring
  have hα : ∀ᶠ n in atTop, c*E n ≤ α n := hmass.mono fun _ hn => hn.1
  have hβ : ∀ᶠ n in atTop, c*E n ≤ β n := hmass.mono fun _ hn => hn.2.1
  obtain ⟨hresV,hM⟩ := cutoff_power_residual_tendsToZero χ (fun n => (Z n).v) E α p
    hvalues hone (by positivity : 0 ≤ 2*C) hc (Eventually.of_forall hE) hEzero
    (Eventually.of_forall hp)
    (Eventually.of_forall fun n x hx => ((Z n).positive_v x hx).le) hV hα
  obtain ⟨hresU,_hM⟩ := cutoff_power_residual_tendsToZero χ (fun n => (Z n).u) E β q
    hvalues hone (by positivity : 0 ≤ 2*C) hc (Eventually.of_forall hE) hEzero
    (Eventually.of_forall hq)
    (Eventually.of_forall fun n x hx => ((Z n).positive_u x hx).le) hU hβ
  refine ⟨fun n => (2*C)^2*E n/c,
    fun n => div_nonneg (mul_nonneg (sq_nonneg _) (hE n).le) hc.le,hM,?_⟩
  filter_upwards [hresV,hresU] with n hnV hnU x hx
  exact ⟨hnV x hx,hnU x hx⟩

end PlanarPDE.AllPathSourceRobin
