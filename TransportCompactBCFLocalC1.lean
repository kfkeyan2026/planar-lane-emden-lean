import TransportCompactBCFC1
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction ContDiff

namespace RadialPower.TransportCorrection
variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A local genuine joint C1 function on a parameter neighbourhood induces
C1 dependence in the actual supremum norm on each fixed compact fibre. -/
theorem compact_fiber_bcf_contDiffAt
    {K : Set Y} (hK : IsCompact K) {U : Set E} (hU : IsOpen U)
    (f : E × Y → ℝ) (hf : ContDiffOn ℝ 1 f (U ×ˢ univ))
    (F : E → K →ᵇ ℝ) (hF : ∀ a x, F a x = f (a, x))
    {a : E} (ha : a ∈ U) : ContDiffAt ℝ 1 F a := by
  obtain ⟨η, hηsupp, _hηcompact, hη, _hηrange, hηa⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (hU.mem_nhds ha)
  let g : E × Y → ℝ := fun z => η z.1 * f z
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1 ∈ tsupport η
    · exact (hη.contDiffAt.comp z contDiffAt_fst).mul
        ((hf z ⟨hηsupp hz, mem_univ _⟩).contDiffAt
          ((hU.prod isOpen_univ).mem_nhds ⟨hηsupp hz, mem_univ _⟩))
    · have he := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
        (continuousAt_fst : ContinuousAt (Prod.fst : E × Y → E) z).tendsto
      apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E × Y => (0 : ℝ)) z).congr_of_eventuallyEq
      filter_upwards [he] with w hw
      change η w.1 * f w = 0
      change η w.1 = 0 at hw
      rw [hw]
      exact zero_mul _
  obtain ⟨G, hG, hGval, _hGder⟩ := compact_fiber_bcf_contDiff hK g hg
  have hηne : η a ≠ 0 := by rw [hηa]; norm_num
  have hH : ContDiffAt ℝ 1 (fun b => (η b)⁻¹ • G b) a :=
    (hη.contDiffAt.inv hηne).smul hG.contDiffAt
  apply hH.congr_of_eventuallyEq
  have hn : ∀ᶠ b in 𝓝 a, η b ≠ 0 := hη.continuous.continuousAt.eventually_ne hηne
  filter_upwards [hn] with b hb
  apply BoundedContinuousFunction.ext
  intro x
  rw [BoundedContinuousFunction.smul_apply, hGval, hF]
  dsimp only [g]
  simp only [smul_eq_mul, inv_mul_cancel_left₀ hb]

end RadialPower.TransportCorrection
