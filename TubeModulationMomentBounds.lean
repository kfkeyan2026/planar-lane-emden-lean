import TubeModulationMomentCalculus
import TubeModulationMatrixNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.TubeModulation
variable {S ι:Type*} [TopologicalSpace S] [Fintype ι] [DecidableEq ι]
local notation "BCF" => S →ᵇ ℝ

omit [Fintype ι] [DecidableEq ι] in
theorem pair_discrepancy_sum_norm (z w:BCF×BCF) :
    ‖z.1+z.2-(w.1+w.2)‖≤2*‖z-w‖ := by
  have he:z.1+z.2-(w.1+w.2)=(z-w).1+(z-w).2:=by
    change z.1+z.2-(w.1+w.2)=(z.1-w.1)+(z.2-w.2)
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by linarith [norm_fst_le (z-w),norm_snd_le (z-w)])

omit [DecidableEq ι] in
theorem modulation_moment_base_bound {X:Type*}
    (I:BCF→L[ℝ]ℝ) (z:BCF×BCF) (Q:X→ι→BCF) (W:X→BCF×BCF) (ξ:X)
    {C:ℝ} (hC:0≤C) (hQ:∀μ,∀b:BCF,|I (Q ξ μ*b)|≤C*‖b‖) :
    ‖modulationMomentMap I z Q W ξ‖≤2*C*‖z-W ξ‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro μ
  change |I (Q ξ μ*(z.1+z.2-((W ξ).1+(W ξ).2)))|≤_
  calc
    _ ≤ C*‖z.1+z.2-((W ξ).1+(W ξ).2)‖:=hQ μ _
    _ ≤ C*(2*‖z-W ξ‖):=mul_le_mul_of_nonneg_left (pair_discrepancy_sum_norm z (W ξ)) hC
    _ = _:=by ring

/-- The actual Frechet derivative of the moving moment map is controlled
by genuine weighted test derivatives and ordinary background tangent moments. -/
theorem modulation_moment_derivative_bound
    (I:BCF→L[ℝ]ℝ) (z:BCF×BCF) {Q:(ι→ℝ)→ι→BCF} {W:(ι→ℝ)→BCF×BCF}
    {t:ι→ℝ} (hQ:DifferentiableAt ℝ Q t) (hW:DifferentiableAt ℝ W t)
    {g e C p:ℝ} (he:0≤e) (hC:0≤C) (hp:0≤p)
    (hDQ:∀μ ν,∀b:BCF,|I (fderiv ℝ Q t (Pi.single ν 1) μ*b)|≤C*p*‖b‖)
    (hDW:∀μ ν,|I (Q t μ*((fderiv ℝ W t (Pi.single ν 1)).1+
      (fderiv ℝ W t (Pi.single ν 1)).2))+(if μ=ν then g else 0)|≤e) :
    ‖fderiv ℝ (modulationMomentMap I z Q W) t-g • ContinuousLinearMap.id ℝ (ι→ℝ)‖≤
      (Fintype.card ι:ℝ)*(e+2*C*p*‖z-W t‖) := by
  apply finite_operator_error_of_entries _ (by positivity)
  intro μ ν
  rw [modulationMomentMap_fderiv_apply I z hQ hW, map_sub]
  have hmov:|I (fderiv ℝ Q t (Pi.single ν 1) μ*(z.1+z.2-((W t).1+(W t).2)))|
      ≤2*C*p*‖z-W t‖:=by
    calc
      _ ≤ C*p*‖z.1+z.2-((W t).1+(W t).2)‖:=hDQ μ ν _
      _ ≤ C*p*(2*‖z-W t‖):=mul_le_mul_of_nonneg_left (pair_discrepancy_sum_norm z (W t))
        (mul_nonneg hC hp)
      _ = _:=by ring
  have hid (a b c:ℝ):a-b-c=a-(b+c):=by ring
  rw [hid]
  exact (abs_sub _ _).trans (by linarith [hDW μ ν])

omit [Fintype ι] [DecidableEq ι] in
theorem discrepancy_bound_from_background_variation {X:Type*} [NormedAddCommGroup X]
    (z:BCF×BCF) (W:X→BCF×BCF) (t:X) {C:ℝ}
    (hW:‖W t-W 0‖≤C*‖t‖) : ‖z-W t‖≤‖z-W 0‖+C*‖t‖ := by
  calc
    _ ≤ ‖z-W 0‖+‖W 0-W t‖:=norm_sub_le_norm_sub_add_norm_sub z (W 0) (W t)
    _ = ‖z-W 0‖+‖W t-W 0‖:=by rw [norm_sub_rev (W 0) (W t)]
    _ ≤ _:=add_le_add le_rfl hW

end RadialPower.TubeModulation
