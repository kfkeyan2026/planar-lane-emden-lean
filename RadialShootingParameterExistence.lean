import RadialShootingDifferenceQuotients
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology Uniformity
noncomputable section

namespace RadialShooting

lemma exists_limit_of_cauchy_bound {F : ℝ → ℝ} {C : ℝ}
    (hb : ∀ h k : ℝ, h ≠ 0 → k ≠ 0 → |h| ≤ 1 → |k| ≤ 1 →
      |F h-F k| ≤ C*(|h|+|k|)) :
    ∃ P : ℝ, Tendsto F (𝓝[≠] 0) (𝓝 P) := by
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ |h| ≤ 1 := by
    have hnb : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ∈ Ioo (-1) 1 :=
      (show ∀ᶠ h : ℝ in 𝓝 0, h ∈ Ioo (-1) 1 from
        Ioo_mem_nhds (by norm_num) (by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hnb] with h hn ht
    exact ⟨by simpa using hn,abs_le.mpr ⟨ht.1.le,ht.2.le⟩⟩
  have habs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun p : ℝ × ℝ => C*(|p.1|+|p.2|))
      ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 0) := by
    simpa using ((habs.comp tendsto_fst).add (habs.comp tendsto_snd)).const_mul C
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hlim
  filter_upwards [hsmall.prod_mk hsmall] with p hp
  simpa only [Real.dist_eq] using hb p.1 p.2 hp.1.1 hp.2.1 hp.1.2 hp.2.2

/-- Genuine parameter differentiability is derived from the nonlinear family
alone. No linearized solution or parameter derivative data is assumed. The
existence of the nonlinear family remains an explicit input. -/
theorem solution_family_differentiable (family : ∀ s : ℝ, Solution s)
    {s r : ℝ} (hr : 0 ≤ r) :
    DifferentiableAt ℝ (fun a => (family a).u r) s ∧
      DifferentiableAt ℝ (fun a => (family a).v r) s := by
  have hU : ∃ P, Tendsto (fun h => quotientU family s h r) (𝓝[≠] 0) (𝓝 P) := by
    apply exists_limit_of_cauchy_bound
    intro h k hh0 hk0 hh hk
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (difference_quotients_cauchy_bound (family := family) (s := s) hh0 hk0 hh hk hr)
  have hV : ∃ Q, Tendsto (fun h => quotientV family s h r) (𝓝[≠] 0) (𝓝 Q) := by
    apply exists_limit_of_cauchy_bound
    intro h k hh0 hk0 hh hk
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      (difference_quotients_cauchy_bound (family := family) (s := s) hh0 hk0 hh hk hr)
  obtain ⟨P,hP⟩ := hU
  obtain ⟨Q,hQ⟩ := hV
  constructor
  · apply HasDerivAt.differentiableAt (f' := P)
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [quotientU, smul_eq_mul, div_eq_mul_inv, mul_comm] using hP
  · apply HasDerivAt.differentiableAt (f' := -Q)
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    convert! hQ.neg using 1
    funext h
    dsimp [quotientV]
    ring

def parameterP (family : ∀ s : ℝ, Solution s) (s r : ℝ) : ℝ :=
  deriv (fun a => (family a).u r) s

def parameterQ (family : ∀ s : ℝ, Solution s) (s r : ℝ) : ℝ :=
  -deriv (fun a => (family a).v r) s

theorem quotient_tendsto_parameter_derivatives (family : ∀ s : ℝ, Solution s)
    {s r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun h => quotientU family s h r) (𝓝[≠] 0) (𝓝 (parameterP family s r)) ∧
      Tendsto (fun h => quotientV family s h r) (𝓝[≠] 0) (𝓝 (parameterQ family s r)) := by
  have hd := solution_family_differentiable (family := family) (s := s) hr
  constructor
  · simpa only [quotientU,parameterP,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      hd.1.hasDerivAt.tendsto_slope_zero
  · convert! hd.2.hasDerivAt.tendsto_slope_zero.neg using 1
    funext h
    dsimp [quotientV]
    ring

end RadialShooting

#print axioms RadialShooting.exists_limit_of_cauchy_bound
#print axioms RadialShooting.solution_family_differentiable
#print axioms RadialShooting.quotient_tendsto_parameter_derivatives
