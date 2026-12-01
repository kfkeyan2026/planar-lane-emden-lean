import PaperMorseAmplitudeUpper
import PaperMorseActualThresholdModes
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction BoundaryGeometry.HolderGeometry
open RadialPower
open RadialPower.Matching RadialPower.ReducedEquations RadialPower.ProjectedLinear
open RadialPower.LinearBarrier RadialPower.ProjectionCell RadialPower.Geometric
local notation "E" => PlanarPDE.Plane

/-- The same original scalar family has exactly N amplitude modes above a
fixed large spectral threshold. No near-one inertia is asserted here. -/
theorem actual_large_mode_index_exact (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P l r σ:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    (hη:0<η) (hM:0<M) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))))
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (hin:SelectedInnerScale A Ξ)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region) ∧
      EqOn (Z n).v ((A (p n) (hp n)).correctedV (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    (a:Fin N→E) (ha:a∈admissibleConfigurations N D.region)
    (hout:SelectedOuterLimit A Ξ a) (hE:SelectedEnergyLimit A Ξ a)
    (hker:∀n,ClassicalNondegenerate D (Z n)) :
    ∃R:ℝ,1≤R ∧∀ᶠn in atTop,
      IsGreatest (PaperRelativeIndex.negativeDimensions (fun s:Energy D.isOpen=>
        inner ℝ ((R • (1:Energy D.isOpen→L[ℝ]Energy D.isOpen)-weightU D (Z n) (hp2 n)) s) s)) N := by
  classical
  obtain ⟨B,hB⟩:=actual_uniform_large_mode_bound D hb hg hholder hα hα1 hJ hk₀ hk hσ hm hρ hH
    hCg hη hM hK hinside hdisj A Ξ hin p hp hp2 hpt κ hκ Z hZ
  let R:ℝ:=max B 1
  refine ⟨R,le_max_right _ _,?_⟩
  filter_upwards [hB,actual_selected_scalar_spectral_separation D hb hg A Ξ a ha hout hE
    p hp hp2 hpt κ hκ Z (fun n=>(hZ n).1) R] with n hn hN
  refine ⟨hN,?_⟩
  intro e he
  by_contra hlt
  have hNe:N+1≤e:=Nat.succ_le_iff.mpr (lt_of_not_ge hlt)
  obtain ⟨mu,g,hg',hmode⟩:=scalar_threshold_modes_of_negative_space D hg (hp2 n) (Z n)
    (hker n) (show 1≤R from le_max_right _ _) he
  let j:Fin (N+1)↪Fin e:=Fin.castLEEmb hNe
  have hgo:Orthonormal ℝ (fun i=>g (j i)):=hg'.comp j j.injective
  apply hn
  refine ⟨fun i=>g (j i),fun i=>mu (j i),fun i=>
    (le_max_left B 1).trans_lt (hmode (j i)).1,fun i=>(hmode (j i)).2,?_,?_⟩
  · intro i hz
    dsimp only at hz
    have hh:=hgo.norm_eq_one i
    rw [hz,norm_zero] at hh
    norm_num at hh
  · intro i k hik
    exact hgo.2 hik

end PlanarArxiv.GroundStateEnergy
