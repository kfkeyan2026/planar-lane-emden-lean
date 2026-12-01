import PaperMorseMulticoreLower
import PaperMorseSelectedOuter
import PaperConstructionSelectedEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction
open RadialPower.Matching RadialPower.ReducedEquations RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

/-- On the actual selected scalar construction, the energy atoms and the
verified outer Green expansion supply all N negative core directions.
This is a lower bound only; no translation/dilation spectral count is asserted. -/
theorem actual_selected_scalar_index_lower (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (a:Fin N→E)
    (ha:a∈admissibleConfigurations N D.region)
    (hout:SelectedOuterLimit A Ξ a) (hE:SelectedEnergyLimit A Ξ a)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region)):
    ∀ᶠn in atTop,N∈PaperRelativeIndex.negativeDimensions (physicalQ D (Z n) (hp2 n) (hp2 n)):=by
  have hmass:0<2*Real.pi*Real.exp 1*radialB 1:=by
    rw[(canonical_masses_closed_form zero_lt_one).2]
    positivity
  apply scalar_multicore_index_lower D p hp2 hpt Z a ha hmass
  · intro φ
    have hk:Tendsto (fun _ : ℕ=>(κ:ℝ)) atTop (𝓝 (1:ℝ)):=by
      simpa only[hκ] using (tendsto_const_nhds:Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1))
    have hh:=(hE.energy_measures p hp hpt (fun _=>κ) 1 hk zero_lt_one φ).2
    simp only[hκ,one_mul] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n=>by
      dsimp only
      congr 1
      apply setIntegral_congr_fun D.isOpen.measurableSet
      intro x hx
      dsimp only
      rw[hZ n (subset_closure hx)]
  · intro T hT hsub ε hε
    filter_upwards[selected_outer_unscaled_zero D hb hg A Ξ a ha hout p hp hp2 hpt κ T hT hsub ε hε]
      with n hn
    intro x hx
    rw[hZ n (hsub hx).1]
    exact hn x hx

end PlanarArxiv.GroundStateEnergy
