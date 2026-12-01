import GeneralEndpointSourceUniformScaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology

namespace PlanarPDE.DiskAllPath

/-- Uniform convergence remains valid for a varying bounded coefficient
when the actual coefficient differs from it by a genuinely vanishing error. -/
theorem uniform_smul_varying {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} {f : ℕ → X → Y} {g : X → Y} {c C : ℕ → ℝ} {B M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hgb : ∀ x ∈ K, ‖g x‖ ≤ B)
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ‖f n x-g x‖ < ε)
    (hcb : ∀ᶠ n in atTop, |C n| ≤ M)
    (hc : Tendsto (fun n => c n-C n) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ‖c n • f n x-C n • g x‖ < ε := by
  intro ε hε
  have hc1 : ∀ᶠ n in atTop, |c n-C n| < 1 := by
    simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp hc) 1 zero_lt_one
  have hcε : ∀ᶠ n in atTop, |c n-C n| < ε/(2*(B+1)) := by
    simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp hc)
      (ε/(2*(B+1))) (by positivity)
  filter_upwards [hcb,hc1,hcε,hf (ε/(2*(M+1))) (by positivity)] with n hn hn1 hnε hfn
  intro x hx
  have hcn : |c n| ≤ M+1 := by
    have ht := abs_add_le (c n-C n) (C n)
    rw [sub_add_cancel] at ht
    linarith
  have heq : c n • f n x-C n • g x =
      c n • (f n x-g x)+(c n-C n) • g x := by module
  rw [heq]
  have hh := norm_add_le (c n • (f n x-g x)) ((c n-C n) • g x)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  have hb1 := mul_le_mul_of_nonneg_right hcn (norm_nonneg (f n x-g x))
  have hb2 : |c n-C n| *‖g x‖ ≤ |c n-C n| *(B+1) :=
    mul_le_mul_of_nonneg_left ((hgb x hx).trans (by linarith)) (abs_nonneg _)
  have hs1 : (M+1)*‖f n x-g x‖ < ε/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*(M+1))).mp (hfn x hx)
    nlinarith
  have hs2 : |c n-C n| *(B+1) < ε/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*(B+1))).mp hnε
    nlinarith
  linarith

end PlanarPDE.DiskAllPath
