import PaperMorseSelectedLower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction RadialPower.Matching
local notation "E" => PlanarPDE.Plane

/-- The scalar lower bound holds for every sufficiently large real p on
the same construction family, not only along a preselected sequence. -/
theorem actual_selected_scalar_index_lower_uniform (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (a:Fin N→E)
    (ha:a∈admissibleConfigurations N D.region)
    (hout:SelectedOuterLimit A Ξ a) (hE:SelectedEnergyLimit A Ξ a)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1)
    (Z:∀p:ℝ,P≤p→2≤p→Solution D p p)
    (hZ:∀p hp hp2,EqOn (Z p hp hp2).u ((A p hp).correctedU (κ,Ξ p hp κ)) (closure D.region)):
    ∀ᶠp:ℝ in atTop,∀hp:P≤p,∀hp2:2≤p,
      N∈PaperRelativeIndex.negativeDimensions (physicalQ D (Z p hp hp2) hp2 hp2):=by
  classical
  by_contra h
  have hbad:∀R:ℝ,∃p:ℝ,R≤p ∧∃hp:P≤p,∃hp2:2≤p,
      N∉PaperRelativeIndex.negativeDimensions (physicalQ D (Z p hp hp2) hp2 hp2):=by
    intro R
    by_contra hh
    apply h
    apply eventually_atTop.mpr
    refine ⟨R,?_⟩
    push Not at hh
    exact hh
  choose p hpn hp hp2 hf using fun n:ℕ=>hbad (n:ℝ)
  have hpt:Tendsto p atTop atTop:=tendsto_atTop_mono hpn tendsto_natCast_atTop_atTop
  have hn:=actual_selected_scalar_index_lower D hb hg A Ξ a ha hout hE p hp hp2 hpt κ hκ
    (fun n=>Z (p n) (hp n) (hp2 n)) (fun n=>hZ (p n) (hp n) (hp2 n))
  obtain ⟨n,hn⟩:=hn.exists
  exact hf n hn

end PlanarArxiv.GroundStateEnergy
