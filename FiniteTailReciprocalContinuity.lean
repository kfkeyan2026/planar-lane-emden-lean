import FiniteTailSourceContinuity
import FiniteTailSourceChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem reciprocalSource_composed_directionalJet_continuousOn
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : ComplexPotentialData) (N : ℕ)
    {γ : H → SquaredProfileParameter} {x : H}
    (hγ : ContDiffAt ℝ N γ x) (hp : 0 < (γ x).1)
    (horder : (N : ℝ)*(γ x).1 < 1) (v : Fin N → H) :
    ContinuousOn (fun r => iteratedFDeriv ℝ N
      (fun y => d.reciprocalSource (γ y) r) x v) (Ici 0) := by
  let η : H → SquaredProfileParameter := fun y => (Real.sqrt (γ y).1,(γ y).2)
  have hη : ContDiffAt ℝ N η x := (hγ.fst.sqrt hp.ne').prodMk hγ.snd
  have hsq : (N : ℝ)*(η x).1^2 < 1 := by
    simpa only [η,Real.sq_sqrt hp.le] using horder
  have hc := d.squaredSource_composed_directionalJet_continuousOn N hη hsq v
  apply hc.congr
  intro r _
  have he : (fun y => d.reciprocalSource (γ y) r) =ᶠ[𝓝 x]
      (fun y => d.squaredSource (η y) r) := by
    filter_upwards [hγ.continuousAt.fst.eventually (Ioi_mem_nhds hp)] with y hy
    simp only [reciprocalSource,squaredSource,η,
      Real.sq_sqrt hy.le]
  exact congrArg (fun A => A v) (he.iteratedFDeriv ℝ N).eq_of_nhds

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.reciprocalSource_composed_directionalJet_continuousOn
