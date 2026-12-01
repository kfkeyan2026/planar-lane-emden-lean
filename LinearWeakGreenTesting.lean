import ProjectionWeakVariationalPoisson
import ProjectionWeakDataSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
noncomputable section
namespace RadialPower.ProjectedLinear
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A literal compact C2 test with support inside the domain is itself
a genuine all-H01 Poisson solution for its actual negative Laplacian. -/
theorem compact_C2_test_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {T : E → ℝ}
    (hT : ContDiff ℝ 2 T) (hc : HasCompactSupport T) (hs : tsupport T ⊆ Ω) :
    IsH01Poisson Ω (fun x => -Laplacian.laplacian T x) T := by
  have hT1 : ContDiff ℝ 1 T := hT.of_le (by norm_num)
  have hw := contDiff_one_memW1p_two hΩ hb hT1
  have hzero : DeGiorgi.MemH01 T Ω := by
    simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ
      (by norm_num : (1:ℝ)<2) (by simpa using hw) hc hs
  have hLc : Continuous (Laplacian.laplacian T) :=
    continuous_iff_continuousAt.mpr (fun _ => hT.contDiffAt.continuousAt_laplacian)
  apply isH01Poisson_of_compact_tests hΩ
    (continuous_memLp_two_bounded hΩ hb hLc.neg) hzero
  intro w φ hφ
  exact witness_laplacian_test hΩ hb hT w hφ

/-- Symmetry follows from the two true all-H01 weak equations, including
their product integrability, and does not require classical derivatives. -/
theorem isH01Poisson_reciprocity {Ω : Set E} {f g u v : E → ℝ}
    (hu : IsH01Poisson Ω f u) (hv : IsH01Poisson Ω g v) :
    IntegrableOn (fun x => f x*v x) Ω ∧
    IntegrableOn (fun x => g x*u x) Ω ∧
    (∫ x in Ω, f x*v x) = ∫ x in Ω, g x*u x := by
  let wu := hu.1.1.someWitness
  let wv := hv.1.1.someWitness
  have he := hu.2 wu v hv.1 wv
  have hf := hv.2 wv u hu.1 wu
  refine ⟨he.1,hf.1,?_⟩
  rw [← he.2,← hf.2]
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_comm _ _

/-- All derivatives fall on the actual compact C2 test. The unknown is only
the original genuine H01 weak solution, with arbitrary admissible forcing. -/
theorem weak_green_compact_C2_test {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f u T : E → ℝ}
    (hu : IsH01Poisson Ω f u) (hT : ContDiff ℝ 2 T)
    (hc : HasCompactSupport T) (hs : tsupport T ⊆ Ω) :
    IntegrableOn (fun x => f x*T x) Ω ∧
    IntegrableOn (fun x => u x*(-Laplacian.laplacian T x)) Ω ∧
    (∫ x in Ω, f x*T x) = ∫ x in Ω, u x*(-Laplacian.laplacian T x) := by
  simpa only [mul_comm] using isH01Poisson_reciprocity hu
    (compact_C2_test_isH01Poisson hΩ hb hT hc hs)

end RadialPower.ProjectedLinear
