import GeometricCoefficientBounds
import GeometricErrorBounds
import PaperConstructionErrors
import PaperGeometricGreenCentered

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open scoped NNReal
open Set Metric
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Geometric RadialPower.Matching RadialPower.ProjectionCell RadialPower.MatchingGreen
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Genuine canonical geometric errors have one common spatial C1 bound and
vanish at the centers. The physical masses and amplitude ratios are derived
from the actual radial family, rather than supplied as bounded inputs. -/
theorem uniform_actual_geometric_errors {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u E ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hE : 0≤E) {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hρ : 0<ρ) (hinside : ∀ξ∈K, ∀i, ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K, ∀i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C : ℝ, 0<P ∧ 0<C ∧ ∀p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      1<p ∧ 1<κ*p ∧ ∀ξ∈K, ∀z : Fin n→ℝ×ℝ,
      (∀i, |(z i).1|≤E ∧ |(z i).2|≤E) → ∀i : Fin n,
      actualErrorU hΩ hΩb hgraph p κ ξ z i (ξ i)=0 ∧
      actualErrorV hΩ hΩb hgraph p κ ξ z i (ξ i)=0 ∧
      ∀x∈ball (ξ i) (3*ρ),
        ContDiffAt ℝ 1 (actualErrorU hΩ hΩb hgraph p κ ξ z i) x ∧
        ContDiffAt ℝ 1 (actualErrorV hΩ hΩb hgraph p κ ξ z i) x ∧
        |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
          |actualErrorV hΩ hΩb hgraph p κ ξ z i x|≤C*‖x-ξ i‖ ∧
        ‖gradient (actualErrorU hΩ hΩb hgraph p κ ξ z i) x‖+
          ‖gradient (actualErrorV hΩ hΩb hgraph p κ ξ z i) x‖≤C := by
  obtain ⟨P,D,W,hP,hD,hW,hcoeff⟩ := uniform_geometric_coefficients hJ hk₀ hk hE
  obtain ⟨M,hM,hgeom⟩ := canonical_green_uniform_centered_bounds hΩ hΩb hgraph hK hρ hinside hsep
  let C₀ : ℝ := (n:ℝ)*(2*Real.pi*D*(1+W)*M)
  have hC₀ : 0≤C₀ := by dsimp [C₀]; positivity
  refine ⟨P,2*C₀+1,hP,by positivity,?_⟩
  intro p κ hp hκ
  obtain ⟨hpp,hqp,hb,ha⟩ := hcoeff p κ hp hκ
  refine ⟨hpp,hqp,?_⟩
  intro ξ hξ z hz i
  obtain ⟨hzu,hzv⟩ := actual_errors_center hΩ hΩb hgraph p κ ξ z i
  refine ⟨hzu,hzv,?_⟩
  have hH : ∀x∈ball (ξ i) (3*ρ),
      ContDiffAt ℝ 1 (fun y=>regularPartJoint hΩ hΩb hgraph (y,ξ i)) x ∧
      ‖fderiv ℝ (fun y=>regularPartJoint hΩ hΩb hgraph (y,ξ i)) x‖≤M := by
    intro x hx
    have hh := (hgeom ξ hξ i x (ball_subset_closedBall hx)).1
    exact ⟨hh.1,hh.2.2.1⟩
  have hG : ∀j, j≠i → ∀x∈ball (ξ i) (3*ρ),
      ContDiffAt ℝ 1 (fun y=>canonicalGreen hΩ hΩb hgraph (y,ξ j)) x ∧
      ‖fderiv ℝ (fun y=>canonicalGreen hΩ hΩb hgraph (y,ξ j)) x‖≤M := by
    intro j hj x hx
    have hh := (hgeom ξ hξ i x (ball_subset_closedBall hx)).2 j (Ne.symm hj)
    exact ⟨hh.1,hh.2.2.1⟩
  have hu := geometricError_C1_bound
    (fun j=>amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1))
    (fun j=>(shiftedCoefficient p κ (z j).2).1.1)
    (fun x y=>regularPartJoint hΩ hΩb hgraph (x,y))
    (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y))
    (canonicalRobin hΩ hΩb hgraph) ξ i rfl isOpen_ball (convex_ball _ _)
    (mem_ball_self (by positivity)) hD.le hW.le hM.le
    (fun j=>(hb (z j).2 (hz j).2).1)
    (fun j=>(ha (p*concentrationRate κ) (z i).1 (z j).1 (hz i).1 (hz j).1).1) hH hG
  have hv := geometricError_C1_bound
    (fun j=>amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1))
    (fun j=>(shiftedCoefficient p κ (z j).2).1.2)
    (fun x y=>regularPartJoint hΩ hΩb hgraph (x,y))
    (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y))
    (canonicalRobin hΩ hΩb hgraph) ξ i rfl isOpen_ball (convex_ball _ _)
    (mem_ball_self (by positivity)) hD.le hW.le hM.le
    (fun j=>(hb (z j).2 (hz j).2).2)
    (fun j=>(ha (p*concentrationRate κ) (z i).1 (z j).1 (hz i).1 (hz j).1).2) hH hG
  intro x hx
  have hux := hu x hx
  have hvx := hv x hx
  change ContDiffAt ℝ 1 (actualErrorU hΩ hΩb hgraph p κ ξ z i) x ∧
    ‖fderiv ℝ (actualErrorU hΩ hΩb hgraph p κ ξ z i) x‖≤C₀ ∧
    |actualErrorU hΩ hΩb hgraph p κ ξ z i x|≤C₀*‖x-ξ i‖ at hux
  change ContDiffAt ℝ 1 (actualErrorV hΩ hΩb hgraph p κ ξ z i) x ∧
    ‖fderiv ℝ (actualErrorV hΩ hΩb hgraph p κ ξ z i) x‖≤C₀ ∧
    |actualErrorV hΩ hΩb hgraph p κ ξ z i x|≤C₀*‖x-ξ i‖ at hvx
  refine ⟨hux.1,hvx.1,?_,?_⟩
  · nlinarith [hux.2.2,hvx.2.2,norm_nonneg (x-ξ i)]
  · rw [geometric_gradient_norm_eq,geometric_gradient_norm_eq]
    linarith [hux.2.1,hvx.2.1]

end PlanarArxiv.Construction
