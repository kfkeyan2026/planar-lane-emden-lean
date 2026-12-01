import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section
open Filter
open scoped Topology

namespace RadialPower.Matching

theorem moving_linear_evaluation_hasDerivAt
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : ℝ → Y →L[ℝ] Z) {b : ℝ → Y} {b' : Y} {c' : Z}
    (hb : HasDerivAt b b' 0)
    (hfixed : HasDerivAt (fun t => A t (b 0)) c' 0)
    (heval : ContinuousAt (fun p : Y × ℝ => A p.2 p.1) (b', 0)) :
    HasDerivAt (fun t => A t (b t)) (c' + A 0 b') 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpair :
      Tendsto (fun t : ℝ => (slope b 0 t, t))
        (𝓝[≠] 0) (𝓝 (b', 0)) :=
    hb.tendsto_slope.prodMk_nhds ht
  have hmoving :
      Tendsto (fun t : ℝ => A t (slope b 0 t))
        (𝓝[≠] 0) (𝓝 (A 0 b')) :=
    heval.tendsto.comp hpair
  have hsplit (t : ℝ) :
      slope (fun s => A s (b s)) 0 t =
        slope (fun s => A s (b 0)) 0 t + A t (slope b 0 t) := by
    simp only [slope_def_module, sub_zero, map_smul, map_sub, smul_sub]
    abel
  apply hasDerivAt_iff_tendsto_slope.mpr
  exact (hfixed.tendsto_slope.add hmoving).congr'
    (Filter.Eventually.of_forall fun t => (hsplit t).symm)

end RadialPower.Matching
