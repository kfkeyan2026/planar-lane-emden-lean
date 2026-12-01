import PaperConstructionUniformLifting
import ProjectionAmbientFourthLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectionCell
open RadialPower.ProjectionWeak RadialPower.ProjectionSpatial RadialPower.ProjectionTail
open scoped Topology ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
namespace PlanarArxiv.Construction

/-- The actual physical boundary remainders force uniform smallness of every
genuine classical harmonic replacement, with the literal epsilon factor and
all parameters and centers covered by one threshold and constant. -/
theorem actual_physical_harmonic_remainders_uniform {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgeometry : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ α : ℝ≥0} (hgraph : ∀ x ∈ frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα : 0 < α) (hα1 : α < 1) (hα₀ : α ≤ α₀)
    {k₀ k₁ m l u d E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 < p ∧ 2 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ : Plane,Metric.ball ξ d ⊆ Ω → ∀ RU RV : Plane → ℝ,
      ContDiffOn ℝ 2 RU (closure Ω) → ContDiffOn ℝ 2 RV (closure Ω) →
      HarmonicOnNhd RU Ω → HarmonicOnNhd RV Ω →
      EqOn RU (physicalRemainderU a ell ξ) (frontier Ω) →
      EqOn RV (physicalRemainderV a ell ξ) (frontier Ω) →
      ∀ n : ℕ,n ≤ 2 →
        (∀ x ∈ closure Ω,
          ‖iteratedFDerivWithin ℝ n RU (closure Ω) x‖+
            ‖iteratedFDerivWithin ℝ n RV (closure Ω) x‖ ≤
              C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
        (∀ x ∈ closure Ω,∀ y ∈ closure Ω,
          ‖iteratedFDerivWithin ℝ n RU (closure Ω) x-iteratedFDerivWithin ℝ n RU (closure Ω) y‖+
            ‖iteratedFDerivWithin ℝ n RV (closure Ω) x-iteratedFDerivWithin ℝ n RV (closure Ω) y‖ ≤
              C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p*dist x y^(α:ℝ)) := by
  obtain ⟨K,hK,A,hA,hAb⟩ := uniform_harmonic_lifting_bound hΩ hΩb hgeometry hgraph hα hα1 hα₀
  obtain ⟨P,D,hP,hD,hDb⟩ := actual_physical_remainder_uniform_ambient_four_lifting
    hΩ hΩb hK.isBounded hJ hk₀ hk hm hd hE
  refine ⟨P,2*A*D,hP,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,hstart,hactual⟩ := hDb p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,hstart,?_⟩
  intro a ξ hball RU RV hRU hRV hRUH hRVH hRUb hRVb n hn
  obtain ⟨hF,hG,hFb,hGb,hjets⟩ := hactual a ξ hball
  let M : ℝ := D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  have hp0 : 0 < p := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hFj (x : Plane) (hx : x ∈ K) (j : ℕ) (hj : j ≤ 4) :
      ‖iteratedFDeriv ℝ j (fun y => exteriorCutoff ξ d hd y*physicalRemainderU a ell ξ y) x‖ ≤ M :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hjets x hx j hj)
  have hGj (x : Plane) (hx : x ∈ K) (j : ℕ) (hj : j ≤ 4) :
      ‖iteratedFDeriv ℝ j (fun y => exteriorCutoff ξ d hd y*physicalRemainderV a ell ξ y) x‖ ≤ M :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hjets x hx j hj)
  have hU := hAb _ hF M hM hFj RU hRU hRUH (hRUb.trans hFb.symm) n hn
  have hV := hAb _ hG M hM hGj RV hRV hRVH (hRVb.trans hGb.symm) n hn
  constructor
  · intro x hx
    exact (add_le_add (hU.1 x hx) (hV.1 x hx)).trans_eq (by dsimp [M]; ring)
  · intro x hx y hy
    exact (add_le_add (hU.2 x hx y hy) (hV.2 x hx y hy)).trans_eq (by dsimp [M]; ring)

end PlanarArxiv.Construction
