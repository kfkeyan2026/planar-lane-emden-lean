import ProjectionHalfPlaneReflectionLp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem transition_deriv_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_lt_nhds ht] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    rw [he.deriv_eq]
    exact deriv_const _ _
  · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_gt_nhds ht] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
    rw [he.deriv_eq]
    exact deriv_const _ _

theorem transition_deriv_hasCompactSupport : HasCompactSupport (deriv Real.smoothTransition) := by
  apply (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  have hh : t < 0 ∨ 1 < t := by
    simpa only [mem_Icc,not_and_or,not_le] using hn
  exact ht (transition_deriv_eq_zero hh)

theorem transition_deriv_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).continuous_deriv_one
  obtain ⟨K,hK⟩ := (transition_deriv_hasCompactSupport.isCompact_range hd).exists_bound_of_continuousOn
    continuous_id.continuousOn
  refine ⟨max K 0,le_max_right _ _,fun t => ?_⟩
  exact (hK _ ⟨t,rfl⟩).trans (le_max_left _ _)

def halfPlaneCutoff (n : ℕ) (x : E) : ℝ :=
  Real.smoothTransition (((n : ℝ)+1)*x 1-1)

theorem halfPlaneCutoff_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (halfPlaneCutoff n) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (EuclideanSpace.proj 1 : E →L[ℝ] ℝ).contDiff).sub contDiff_const)

theorem halfPlaneCutoff_mem_Icc (n : ℕ) (x : E) : halfPlaneCutoff n x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem halfPlaneCutoff_eq_zero {n : ℕ} {x : E} (hx : ((n : ℝ)+1)*x 1 ≤ 1) :
    halfPlaneCutoff n x = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)

theorem halfPlaneCutoff_eventually_one {x : E} (hx : x ∈ UpperHalfPlane) :
    ∀ᶠ n : ℕ in atTop, halfPlaneCutoff n x = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / x 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx0 : 0 < x 1 := hx
  have hnn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  apply Real.smoothTransition.one_of_one_le
  have hh : 2 < (N : ℝ)*x 1 := (div_lt_iff₀ hx0).mp hN
  nlinarith

theorem halfPlaneCutoff_fderiv (n : ℕ) (x : E) (v : E) :
    fderiv ℝ (halfPlaneCutoff n) x v =
      deriv Real.smoothTransition (((n : ℝ)+1)*x 1-1) * (((n : ℝ)+1)*v 1) := by
  have hlin : HasFDerivAt (fun x : E => ((n : ℝ)+1)*x 1-1)
      (((n : ℝ)+1) • (EuclideanSpace.proj 1 : E →L[ℝ] ℝ)) x :=
    (((EuclideanSpace.proj 1 : E →L[ℝ] ℝ).hasFDerivAt).const_mul ((n : ℝ)+1)).sub_const 1
  have hs := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable one_ne_zero
    (((n : ℝ)+1)*x 1-1)).hasDerivAt
  have h := hs.comp_hasFDerivAt x hlin
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

theorem halfPlaneCutoff_tangent_deriv (n : ℕ) (x : E) :
    fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single 0 1) = 0 := by
  rw [halfPlaneCutoff_fderiv]
  simp

theorem halfPlaneCutoff_deriv_eventually_zero {x : E} (hx : x ∈ UpperHalfPlane) :
    ∀ᶠ n : ℕ in atTop, fderiv ℝ (halfPlaneCutoff n) x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (3 / x 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx0 : 0 < x 1 := hx
  have hnn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hh : 3 < (N : ℝ)*x 1 := (div_lt_iff₀ hx0).mp hN
  ext v
  rw [halfPlaneCutoff_fderiv,transition_deriv_eq_zero (Or.inr (by nlinarith))]
  simp

theorem halfPlaneCutoff_test_support (n : ℕ) (ψ : E → ℝ) :
    tsupport (fun x => halfPlaneCutoff n x * ψ x) ⊆ UpperHalfPlane := by
  have hsub : tsupport (fun x => halfPlaneCutoff n x * ψ x) ⊆
      {x : E | 1 ≤ ((n : ℝ)+1)*x 1} := by
    apply closure_minimal _ (isClosed_le continuous_const
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
    intro x hx
    by_contra hn
    apply hx
    change halfPlaneCutoff n x * ψ x = 0
    rw [halfPlaneCutoff_eq_zero (le_of_lt (lt_of_not_ge hn)),zero_mul]
  intro x hx
  have hh := hsub hx
  change 1 ≤ ((n : ℝ)+1)*x 1 at hh
  change 0 < x 1
  have hn : 0 < (n : ℝ)+1 := by positivity
  by_contra hneg
  have hp := mul_nonpos_of_nonneg_of_nonpos hn.le (le_of_not_gt hneg)
  linarith

theorem halfPlaneCutoff_normal_product_bound {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hder : ∀ t, |deriv Real.smoothTransition t| ≤ K)
    {ψ : E → ℝ} (hψ : ∀ x ∈ UpperHalfPlane, |ψ x| ≤ C * x 1)
    (n : ℕ) {x : E} (hx : x ∈ UpperHalfPlane) :
    |fderiv ℝ (halfPlaneCutoff n) x (EuclideanSpace.single 1 1) * ψ x| ≤ 2*K*C := by
  rw [halfPlaneCutoff_fderiv]
  simp only [PiLp.single_apply,ite_true,mul_one]
  let a : ℝ := (n : ℝ)+1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  by_cases hz : deriv Real.smoothTransition (a*x 1-1) = 0
  · change |deriv Real.smoothTransition (a*x 1-1)*a*ψ x| ≤ _
    rw [hz,zero_mul,zero_mul,abs_zero]
    positivity
  have hax : a*x 1 ≤ 2 := by
    by_contra hn
    exact hz (transition_deriv_eq_zero (Or.inr (by linarith)))
  change |deriv Real.smoothTransition (a*x 1-1)*a*ψ x| ≤ _
  calc
    _ = |deriv Real.smoothTransition (a*x 1-1)| * a * |ψ x| := by rw [abs_mul,abs_mul,abs_of_nonneg ha]
    _ ≤ K*a*(C*x 1) := mul_le_mul
      (mul_le_mul_of_nonneg_right (hder _) ha) (hψ x hx) (abs_nonneg _) (mul_nonneg hK ha)
    _ = K*C*(a*x 1) := by ring
    _ ≤ K*C*2 := mul_le_mul_of_nonneg_left hax (mul_nonneg hK hC)
    _ = 2*K*C := by ring

end RadialPower.ProjectionBoundaryRegularity
