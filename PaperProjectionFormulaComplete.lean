import PaperConstructionProjectionClassical
import PaperProjectionPhysicalHarmonicSmallness
import PaperProjectionOuterErrorC1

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

/-- The complete spatial projection assertion: actual classical and H01
Dirichlet projections, the literal canonical Green formulas, harmonic errors
with true global C2-alpha bounds, and actual outer C1 errors including boundary
points. The common threshold and constants precede every physical parameter,
profile and separated center. No derivative in a moving center is asserted. -/
theorem actual_full_projection_formula {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgeometry : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ α : ℝ≥0} (hgraph : ∀ x ∈ frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα : 0 < α) (hα1 : α < 1) (hα₀ : α ≤ α₀)
    {k₀ k₁ m l u d ρ E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hρ : 0 < ρ) (hE : 0 ≤ E) :
    ∃ P C D : ℝ,0 < P ∧ 0 < C ∧ 0 < D ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 < p ∧ 2 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ : Plane,∀ hball : Metric.ball ξ d ⊆ Ω,
      let L := p*concentrationRate κ+ell
      let A := amplitudeU p (κ*p) L
      let B := amplitudeV p (κ*p) L
      let δ := Real.exp (-L)
      let U := fun x : Plane => (A/(κ*p))*((κ*p)+a.u (δ⁻¹*‖x-ξ‖))
      let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
      let H := greenRegularPart hΩ hΩb hgeometry ξ (hball (Metric.mem_ball_self hd))
    let G := fun x : Plane => Real.log (1/‖x-ξ‖)/(2*Real.pi)-H x
      ∃ RU RV : Plane → ℝ,
        ContDiffOn ℝ 2 RU (closure Ω) ∧ ContDiffOn ℝ 2 RV (closure Ω) ∧
        HarmonicOnNhd RU Ω ∧ HarmonicOnNhd RV Ω ∧
        EqOn RU (physicalRemainderU a ell ξ) (frontier Ω) ∧
        EqOn RV (physicalRemainderV a ell ξ) (frontier Ω) ∧
        let PU := fun x => (A/(κ*p))*(a.u (δ⁻¹*‖x-ξ‖)-tailC a+massA a*L-
          2*Real.pi*massA a*H x)-RU x
        let PV := fun x => (B/p)*(a.v (δ⁻¹*‖x-ξ‖)-tailD a+massB a*L-
          2*Real.pi*massB a*H x)-RV x
        IsH01Poisson Ω (fun x => (max (V x) 0)^p) PU ∧
        IsH01Poisson Ω (fun x => (max (U x) 0)^(κ*p)) PV ∧
        ContDiffOn ℝ 2 PU (closure Ω) ∧ ContDiffOn ℝ 2 PV (closure Ω) ∧
        EqOn PU (fun _ => 0) (frontier Ω) ∧ EqOn PV (fun _ => 0) (frontier Ω) ∧
        (∀ x ∈ Ω,-Laplacian.laplacian PU x=(max (V x) 0)^p) ∧
        (∀ x ∈ Ω,-Laplacian.laplacian PV x=(max (U x) 0)^(κ*p)) ∧
        (∀ n : ℕ,n ≤ 2 →
          (∀ x ∈ closure Ω,
            ‖iteratedFDerivWithin ℝ n RU (closure Ω) x‖+
              ‖iteratedFDerivWithin ℝ n RV (closure Ω) x‖ ≤
                C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
          (∀ x ∈ closure Ω,∀ y ∈ closure Ω,
            ‖iteratedFDerivWithin ℝ n RU (closure Ω) x-iteratedFDerivWithin ℝ n RU (closure Ω) y‖+
              ‖iteratedFDerivWithin ℝ n RV (closure Ω) x-iteratedFDerivWithin ℝ n RV (closure Ω) y‖ ≤
                C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p*dist x y^(α:ℝ))) ∧
        let EU := fun x => PU x-(2*Real.pi*A*massA a/(κ*p))*G x
        let EV := fun x => PV x-(2*Real.pi*B*massB a/p)*G x
        ∀ x ∈ closure Ω,ρ ≤ ‖x-ξ‖ →
          ContDiffWithinAt ℝ 1 EU (closure Ω) x ∧
          ContDiffWithinAt ℝ 1 EV (closure Ω) x ∧
          ∀ n : ℕ,n ≤ 1 →
            ‖iteratedFDerivWithin ℝ n EU (closure Ω) x‖+
              ‖iteratedFDerivWithin ℝ n EV (closure Ω) x‖ ≤
                D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₁,C,hP₁,hC,hsmall⟩ := actual_physical_harmonic_remainders_uniform
    hΩ hΩb hgeometry hgraph hα hα1 hα₀ hJ hk₀ hk hm hd hE
  obtain ⟨R,_hR,hRb⟩ := bounded_domain_uniform_radius hΩb
  obtain ⟨P₂,D,hP₂,hD,houter⟩ := actual_outer_green_C1_transfer (R := R)
    hΩ hΩb hgeometry hJ hk₀ hk hm hρ hE
  refine ⟨max P₁ P₂,C,D+C,lt_of_lt_of_le hP₁ (le_max_left _ _),hC,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hp
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans hp
  obtain ⟨hp2,hq2,hstart,hrem⟩ := hsmall p κ s ell hp₁ hκ hs hell
  obtain ⟨_,_,_,hout⟩ := houter p κ s ell hp₂ hκ hs hell
  refine ⟨hp2,hq2,hstart,?_⟩
  intro a ξ hball
  dsimp only
  obtain ⟨RU,RV,hRU,hRV,hRUH,hRVH,hRUb,hRVb,hPU,hPV,hPUreg,hPVreg,hPUz,hPVz,hPUeq,hPVeq⟩ :=
    actual_classical_projection_formula hΩ hΩb hgeometry
      (fun x hx => (hgraph x hx).of_exponent_le hα₀) hα hα1 a hp2 hq2 ell ξ hd hball
  have hremb := hrem a ξ hball RU RV hRU hRV hRUH hRVH hRUb hRVb
  have hξ : ξ ∈ Ω := hball (Metric.mem_ball_self hd)
  have hb := hout a ξ hξ RU RV (hRU.of_le (by norm_num)) (hRV.of_le (by norm_num)) C
    (fun x hx n hn => (hremb n (by omega)).1 x hx)
  refine ⟨RU,RV,hRU,hRV,hRUH,hRVH,hRUb,hRVb,
    hPU,hPV,hPUreg,hPVreg,hPUz,hPVz,hPUeq,hPVeq,hremb,?_⟩
  intro x hx hρx
  exact hb x hx hρx (hRb ξ hξ x hx)

end PlanarArxiv.Construction
