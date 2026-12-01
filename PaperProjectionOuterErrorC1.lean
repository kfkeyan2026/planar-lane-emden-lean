import ProjectionOuterErrorC1
import PaperConstructionGreenLift
import PaperC2UniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ProjectionCell
open RadialPower.ProjectionTail RadialPower.ProjectionSpatial
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual physical part has the same common smallness constant for
every parameter and center. The separate harmonic remainder bound is added
without changing that uniformity; its genuine classical existence and global
smallness are supplied by the independent Dirichlet estimate. -/
theorem actual_outer_green_C1_transfer {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ s ell : ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤E →
      1<p ∧ 1<κ*p ∧ -(κ*p)<s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ : Plane,∀ hξ : ξ∈Ω,∀ RU RV : Plane → ℝ,
      ContDiffOn ℝ 1 RU (closure Ω) → ContDiffOn ℝ 1 RV (closure Ω) →
      ∀ D : ℝ,(∀ x∈closure Ω,∀ n : ℕ,n≤1 →
        ‖iteratedFDerivWithin ℝ n RU (closure Ω) x‖+
          ‖iteratedFDerivWithin ℝ n RV (closure Ω) x‖≤
            D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) →
      let H := greenRegularPart hΩ hΩb hgraph ξ hξ
      ∀ x∈closure Ω,d≤‖x-ξ‖ → ‖x-ξ‖≤R →
        ContDiffWithinAt ℝ 1 (projectionOuterErrorU a ell ξ H RU) (closure Ω) x ∧
        ContDiffWithinAt ℝ 1 (projectionOuterErrorV a ell ξ H RV) (closure Ω) x ∧
        ∀ n : ℕ,n≤1 →
          ‖iteratedFDerivWithin ℝ n (projectionOuterErrorU a ell ξ H RU) (closure Ω) x‖+
            ‖iteratedFDerivWithin ℝ n (projectionOuterErrorV a ell ξ H RV) (closure Ω) x‖≤
            (C+D)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,C,hP,hC,hCb⟩ := actual_physical_remainder_three_jets (R:=R) hJ hk₀ hk hm hd hE
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp1,hq1,hstart,hb⟩ := hCb p κ s ell hp hκ hs hell
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a ξ hξ RU RV hRU hRV D hD
  dsimp only
  intro x hx hdx hxR
  have hne : x≠ξ := fun he => by simpa [he] using hd.trans_le hdx
  obtain ⟨hU,hV,hphysical⟩ := hb a ξ x hdx hxR
  have hh := projection_outer_error_jets_le a ell ξ
    (greenRegularPart hΩ hΩb hgraph ξ hξ) RU RV
    (PlanarArxiv.BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hgraph) hx hne
    (hU.of_le (by norm_num)) (hV.of_le (by norm_num)) (hRU x hx) (hRV x hx)
  refine ⟨hh.1,hh.2.1,?_⟩
  intro n hn
  have hpbound : ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖+
      ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖≤
      C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := hphysical n (by omega)
  have hsmall := (hh.2.2 n hn).trans (add_le_add hpbound (hD x hx n hn))
  calc
    _ ≤ C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p+
        D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := hsmall
    _ = _ := by ring

end PlanarArxiv.Construction
