import SignedGreenCompactKernelFamily
import Mathlib.MeasureTheory.Measure.FiniteMeasure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open RadialPower.SignedGreen
open scoped Topology
namespace PlanarArxiv.Concentration
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

def finiteIntegralFunctional (μ : FiniteMeasure X) : C(X,ℝ) →L[ℝ] ℝ :=
  signedIntegralFunctional (μ : Measure X) (fun _ => 1) (integrable_const 1)

theorem finiteIntegralFunctional_apply (μ : FiniteMeasure X) (φ : C(X,ℝ)) :
    finiteIntegralFunctional μ φ = ∫ x, φ x ∂(μ : Measure X) := by
  change (∫ x, φ x*1 ∂(μ : Measure X))=_
  simp only [mul_one]

theorem finiteIntegralFunctional_norm_le (μ : FiniteMeasure X) :
    ‖finiteIntegralFunctional μ‖ ≤ (μ.mass : ℝ) := by
  change ‖signedIntegralFunctional (μ : Measure X) (fun _ => 1) (integrable_const 1)‖ ≤ ((μ univ) : ℝ)
  rw [←FiniteMeasure.measureReal_eq_coe_coeFn]
  simpa only [abs_one,integral_const,smul_eq_mul,mul_one] using
    signedIntegralFunctional_norm_le (μ : Measure X) (fun _ => 1) (integrable_const 1)

theorem finite_weak_uniform_on_compact_tests {μn : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hw : Tendsto μn atTop (𝓝 μ)) {S : Set C(X,ℝ)} (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ φ ∈ S,
      |(∫ x, φ x ∂(μn n : Measure X))-(∫ x, φ x ∂(μ : Measure X))| < ε := by
  have hmass : Tendsto (fun n => ((μn n).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hw.mass
  obtain ⟨M,hM⟩ := (isBounded_range_of_tendsto _ hmass).exists_norm_le
  let C := max M 0+(μ.mass : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let L := fun n => finiteIntegralFunctional (μn n)-finiteIntegralFunctional μ
  have hLn (n : ℕ) : ‖L n‖ ≤ C := by
    change ‖finiteIntegralFunctional (μn n)-finiteIntegralFunctional μ‖ ≤ C
    have hm : ((μn n).mass : ℝ) ≤ max M 0 := by
      have h := hM _ (mem_range_self n)
      rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    calc
      _ ≤ ‖finiteIntegralFunctional (μn n)‖+‖finiteIntegralFunctional μ‖ :=
        norm_sub_le (finiteIntegralFunctional (μn n)) (finiteIntegralFunctional μ)
      _ ≤ ((μn n).mass : ℝ)+(μ.mass : ℝ) :=
        add_le_add (finiteIntegralFunctional_norm_le (μn n)) (finiteIntegralFunctional_norm_le μ)
      _ ≤ C := by dsimp [C]; linarith only [hm]
  have hLweak (φ : C(X,ℝ)) : Tendsto (fun n => L n φ) atTop (𝓝 0) := by
    have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw
      ((ContinuousMap.equivBoundedOfCompact X ℝ) φ)
    change Tendsto (fun n => ∫ x, φ x ∂(μn n : Measure X)) atTop (𝓝 (∫ x, φ x ∂(μ : Measure X))) at ht
    simpa only [L,sub_apply,finiteIntegralFunctional_apply,sub_self] using
      ht.sub (tendsto_const_nhds (x := ∫ x, φ x ∂(μ : Measure X)))
  have h := uniform_on_compact_of_bounded_functionals L C hC hLn hLweak hS
  simpa only [L,sub_apply,finiteIntegralFunctional_apply] using h

theorem finite_weak_kernel_uniform {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {μn : ℕ → FiniteMeasure X} {μ : FiniteMeasure X} (hw : Tendsto μn atTop (𝓝 μ))
    (k : Y × X → ℝ) (hk : Continuous k) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y : Y,
      |(∫ x, k (y,x) ∂(μn n : Measure X))-(∫ x, k (y,x) ∂(μ : Measure X))| < ε := by
  intro ε hε
  have h := finite_weak_uniform_on_compact_tests hw (compact_kernel_family k hk) ε hε
  filter_upwards [h] with n hn y
  exact hn ((⟨k,hk⟩ : C(Y × X,ℝ)).curry y) ⟨y,rfl⟩

end PlanarArxiv.Concentration
