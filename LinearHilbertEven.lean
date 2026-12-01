import LinearRegularizedHilbertEven
import LinearHilbertCauchyIdentity
import LinearEvenMomentFatou

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- The genuine symmetric principal value Hilbert transform of a compact
C1 datum. The symmetric difference makes the integral integrable at zero. -/
def hilbertTransform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.pi⁻¹*symmetricHilbertIntegral f x

/-- A true Hilbert-transform estimate at every even exponent, obtained
from actual regularized Cauchy kernels and their proved pointwise limit. -/
theorem hilbertTransform_even_pow_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun x : ℝ => hilbertTransform f x^(2*n)) ∧
      (∫ x : ℝ, hilbertTransform f x^(2*n)) ≤ C*(∫ x : ℝ, f x^(2*n)) := by
  obtain ⟨C,hC,hCb⟩ := regularizedHilbert_even_pow_uniform n hn
  refine ⟨C,hC,?_⟩
  intro f hf hfc
  let y : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hy (k : ℕ) : 0 < y k := by dsimp [y]; positivity
  have hyt : Tendsto y atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hy⟩
  let F : ℕ → ℝ → ℝ := fun k => regularizedHilbert f (y k)
  have hF (k : ℕ) := hCb f hf.continuous hfc (y k) (hy k)
  have ht (x : ℝ) : Tendsto (fun k => F k x) atTop (𝓝 (hilbertTransform f x)) := by
    have hh := ((regularizedSymmetricHilbert_tendsto hf hfc x).comp hyt).const_mul Real.pi⁻¹
    have hid (k : ℕ) : F k x = Real.pi⁻¹*regularizedSymmetricHilbert f (y k) x := by
      dsimp [F,regularizedHilbert]
      rw [shiftedCauchyTransform_re_eq_regularizedSymmetricHilbert hf.continuous hfc (hy k)]
    simpa only [hid,hilbertTransform,Function.comp_def] using hh
  apply even_moment_bound_of_tendsto n (fun k => (hF k).1) ?_ (fun k => (hF k).2) ht
  exact mul_nonneg hC.le (integral_nonneg (fun x => (show Even (2*n) from ⟨n,by omega⟩).pow_nonneg (f x)))

end RadialPower.ProjectedLinear
