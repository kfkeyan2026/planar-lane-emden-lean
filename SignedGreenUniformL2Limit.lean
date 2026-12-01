import SignedGreenClassicalWitness
import ProjectionDifferenceForcing
import Mathlib.Topology.MetricSpace.UniformConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem uniform_closure_limit_L2 {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (closure Ω))
    (hg : ContinuousOn g (closure Ω))
    (ht : TendstoUniformlyOn f g atTop (closure Ω)) :
    Tendsto (fun n => l2Size Ω (fun x => f n x-g x)) atTop (𝓝 0) := by
  let L : ℝ := l2Size Ω (fun _ : E => (1:ℝ))
  have hL : 0 ≤ L := l2Size_nonneg _ _
  have h1 : MemLp (fun _ : E => (1:ℝ)) 2 (volume.restrict Ω) :=
    continuous_memLp_two_bounded hΩ hΩb continuous_const
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp ht (ε/(L+1)) (div_pos hε (by positivity)))
  refine ⟨n₀,fun n hn => ?_⟩
  have hnorm := l2Size_le_mul (continuousOn_closure_memLp hΩ hΩb ((hf n).sub hg)) h1
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => by
      have hh := (hn₀ n hn x (subset_closure hx)).le
      simpa only [dist_eq_norm,norm_sub_rev,Real.norm_eq_abs,abs_one,mul_one,Pi.sub_apply] using hh)
  change l2Size Ω (fun x => f n x-g x) ≤ (ε/(L+1))*L at hnorm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (l2Size_nonneg _ _)]
  apply hnorm.trans_lt
  have hlt : L/(L+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  calc
    ε/(L+1)*L = ε*(L/(L+1)) := by ring
    _ < ε*1 := mul_lt_mul_of_pos_left hlt hε
    _ = ε := mul_one _

end RadialPower.SignedGreen

