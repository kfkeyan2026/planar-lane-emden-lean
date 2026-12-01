import GeometricErrors
import PaperConstructionMatching
import PaperProjectionFormulaComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Geometric RadialPower.Matching RadialPower.ProjectionCell RadialPower.MatchingGreen RadialPower.ProjectionWeak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A zeroth-order consequence of the genuine full projection theorem.
Both displayed projections remain the actual H01 Poisson solutions. -/
theorem uniform_classical_projection_value_supply {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀ x ∈ frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u d ρ E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀≤k₁) (hm : 2 < m) (hd : 0 < d) (hρ : 0 < ρ) (hE : 0≤E) :
    ∃P C D:ℝ,0 < P ∧ 0 < C ∧ 0 < D ∧ ∀p κ s ell:ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤E →
      2 < p ∧ 2 < κ*p ∧ ∀a:PowerSolution p (κ*p) s,
      ∀ξ:Plane,Metric.ball ξ d⊆Ω →
      let L:=p*concentrationRate κ+ell
      let H:=fun x=>regularPartJoint hΩ hΩb hgraph (x,ξ)
      let G:=fun x=>canonicalGreen hΩ hΩb hgraph (x,ξ)
      ∃RU RV:Plane→ℝ,
        let PU:=fun x=>projectionLeadingU a ell ξ H x-RU x
        let PV:=fun x=>projectionLeadingV a ell ξ H x-RV x
        IsH01Poisson Ω
          (fun x=>(max ((amplitudeV p (κ*p) L/p)*
            (p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))) 0)^p) PU ∧
        IsH01Poisson Ω
          (fun x=>(max ((amplitudeU p (κ*p) L/(κ*p))*
            ((κ*p)+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))) 0)^(κ*p)) PV ∧
        ContDiffOn ℝ 2 PU (closure Ω) ∧ ContDiffOn ℝ 2 PV (closure Ω) ∧
        EqOn PU (fun _=>0) (frontier Ω) ∧ EqOn PV (fun _=>0) (frontier Ω) ∧
        (∀x∈closure Ω,|RU x|+|RV x|≤C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
        ∀x∈closure Ω,ρ≤‖x-ξ‖ →
          |PU x-(2*Real.pi*amplitudeU p (κ*p) L*massA a/(κ*p))*G x|+
          |PV x-(2*Real.pi*amplitudeV p (κ*p) L*massB a/p)*G x|≤
            D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,C,D,hP,hC,hD,h⟩ := actual_full_projection_formula
    hΩ hΩb hgraph hholder hα hα1 le_rfl hJ hk₀ hk hm hd hρ hE
  refine ⟨P,C,D,hP,hC,hD,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,_hstart,ha⟩ := h p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,?_⟩
  intro a ξ hball
  have hξ:ξ∈Ω:=hball (Metric.mem_ball_self hd)
  obtain ⟨RU,RV,_hRU,_hRV,_hRUH,_hRVH,_hRUb,_hRVb,
    hPU,hPV,hPUreg,hPVreg,hPUz,hPVz,_hPUeq,_hPVeq,hrem,hout⟩ := ha a ξ hball
  dsimp only
  refine ⟨RU,RV,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ,projectionLeadingU] using hPU
  · simpa only [regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ,projectionLeadingV] using hPV
  · convert! hPUreg using 1
    ext x
    simp only [projectionLeadingU,regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ]
  · convert! hPVreg using 1
    ext x
    simp only [projectionLeadingV,regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ]
  · convert! hPUz using 1
    ext x
    simp only [projectionLeadingU,regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ]
  · convert! hPVz using 1
    ext x
    simp only [projectionLeadingV,regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ]
  · intro x hx
    simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] using (hrem 0 (by omega)).1 x hx
  · intro x hx hr
    have hb := (hout x hx hr).2.2 0 (by omega)
    simpa only [regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ,canonicalGreen,projectionLeadingU,projectionLeadingV,
      norm_iteratedFDerivWithin_zero,Real.norm_eq_abs,one_div,Real.log_inv] using hb

end PlanarArxiv.Construction


