import PaperMorseFiniteThreshold
import PaperMorseMulticoreSpectrum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction PaperRelativeIndex
open RadialPower.Matching RadialPower.Geometric RadialPower.ProjectionBoundaryGeometry
local notation "E" => PlanarPDE.Plane

/-- Actual negative test spaces force actual energy-orthonormal eigenmodes
above the threshold, without assuming a min-max theorem or an ordered spectrum. -/
theorem scalar_threshold_modes_of_negative_space (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p:ℝ} (hp:2≤p) (Z:Solution D p p) (hker:ClassicalNondegenerate D Z)
    {R:ℝ} (hR:1≤R) {N:ℕ}
    (hN:N∈negativeDimensions (fun s:Energy D.isOpen=>
      inner ℝ ((R • (1:Energy D.isOpen→L[ℝ]Energy D.isOpen)-weightU D Z hp) s) s)) :
    ∃mu:Fin N→ℝ,∃g:Fin N→Energy D.isOpen,
      Orthonormal ℝ g ∧∀i,R < mu i ∧weightU D Z hp (g i)=mu i • g i := by
  classical
  obtain ⟨d,mu,g,_hindex,hg',he,hpos⟩:=scalar_negative_eigenbasis D hg hp Z hker
  have hpositive:∀x,(∀i,inner ℝ (g i) x=0)→
      0 ≤ inner ℝ (((1:Energy D.isOpen→L[ℝ]Energy D.isOpen)-weightU D Z hp) x) x:=by
    intro x hx
    by_cases hz:x=0
    · simp only [hz,map_zero,inner_zero_left,le_refl]
    · have hh:=(hpos x hx hz).le
      rwa [physicalQ_eq_schur,scalar_schur_operator D hp Z] at hh
  have hcard:=finite_eigenfamily_threshold_bound (weightU D Z hp)
    (weights_selfAdjoint D Z hp hp).2.isSymmetric g hg' mu (fun i=>(he i).2) hpositive hR hN
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N)≤Fintype.card {i:Fin d // R < mu i} by simpa using hcard)
  let j:Fin N→Fin d:=fun i=>(e i).val
  have hj:Function.Injective j:=fun a b hab=>e.injective (Subtype.ext hab)
  exact ⟨fun i=>mu (j i),fun i=>g (j i),hg'.comp j hj,fun i=>⟨(e i).property,(he (j i)).2⟩⟩

/-- On the original selected scalar family, every fixed large threshold
eventually has at least N true orthonormal modes above it. -/
theorem actual_selected_scalar_large_modes (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (a:Fin N→E)
    (ha:a∈admissibleConfigurations N D.region)
    (hout:SelectedOuterLimit A Ξ a) (hE:SelectedEnergyLimit A Ξ a)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    (hker:∀n,ClassicalNondegenerate D (Z n)) (R:ℝ) :
    ∀ᶠn in atTop,∃mu:Fin N→ℝ,∃g:Fin N→Energy D.isOpen,
      Orthonormal ℝ g ∧∀i,R < mu i ∧weightU D (Z n) (hp2 n) (g i)=mu i • g i := by
  filter_upwards [actual_selected_scalar_spectral_separation D hb hg A Ξ a ha hout hE
    p hp hp2 hpt κ hκ Z hZ (max R 1)] with n hn
  obtain ⟨mu,g,hg',he⟩:=scalar_threshold_modes_of_negative_space D hg (hp2 n) (Z n) (hker n)
    (le_max_right R 1) hn
  exact ⟨mu,g,hg',fun i=>⟨(le_max_left R 1).trans_lt (he i).1,(he i).2⟩⟩

end PlanarArxiv.GroundStateEnergy
