import PaperTransportProjectionOperatorRegular
import PaperTransportHarmonicOperatorMatched
import TransportMatchedCellCurve

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric ProjectionCell Transport ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal projected bubble has the same derivative along every
spatial curve with the given initial velocity. All cell, coefficient and
harmonic differentiation is established for the original objects. -/
theorem uniform_matched_projection_curve_hasDerivAt
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u E M d : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hE : 0≤E) (hM : 0≤M) (hd : 0<d) :
    ∃ P : ℝ, 0<P ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
    ∀ hp : 1<p,∀ hq : 1<κ*p,∀ n : ℕ,
    ∀ z : (Fin n→Plane)→Fin n→ℝ×ℝ,∀ ξ : Fin n→Plane,
    DifferentiableAt ℝ z ξ → ∀ j : Fin n,
    |(z ξ j).1|≤E → |(z ξ j).2|≤E → physicalMatchingS p κ z j ξ∈Icc l u →
    ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤M →
    ∀ v : Fin n→Plane,‖v‖≤1 → Metric.ball (ξ j) d⊆Ω →
    ∀ RU RV : ℝ→Fin n→Plane→ℝ,
    (∀ᶠ t in 𝓝 (0:ℝ),
      ContinuousOn (RU t j) (closure Ω) ∧ ContinuousOn (RV t j) (closure Ω) ∧
      HarmonicOnNhd (RU t j) Ω ∧ HarmonicOnNhd (RV t j) Ω ∧
      EqOn (RU t j) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
      EqOn (RV t j) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
    ∀ x∈Ω,∀ W : Plane,∀ X : ℝ→Plane,HasDerivAt X W 0 → X 0=x →
      HasDerivAt (fun t : ℝ=>matchedProjectionU hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) j (X t))
        (deriv (fun t : ℝ=>matchedProjectionU hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) j (x+t • W)) 0) 0 ∧
      HasDerivAt (fun t : ℝ=>matchedProjectionV hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RV t) j (X t))
        (deriv (fun t : ℝ=>matchedProjectionV hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RV t) j (x+t • W)) 0) 0 := by
  obtain ⟨P₀,C,hP₀,_hC,hharm⟩ := uniform_matched_harmonic_operator_C1
    hΩ hb hgraph hJ hk₀ hk hm hE hM hd
  obtain ⟨P₁,_hP₁,hcell⟩ := actual_matched_cell_curve_hasDerivAt hJ hk₀
  obtain ⟨P₂,D,_hP₂,_hD,hcoef⟩ :=
    RadialPower.Matching.ExpansionParameterInterval.uniform_shifted_coefficient_jets hJ hk₀ hk hE
  refine ⟨max P₀ (max P₁ P₂),hP₀.trans_le (le_max_left _ _),?_⟩
  intro p κ hpP hκ hp hq n z ξ hz j hell ht hs hvel v hv hball RU RV hR x hx W X hX hX0
  have hp₀ := (le_max_left P₀ _).trans hpP
  have hp₁ := (le_max_left P₁ _).trans ((le_max_right P₀ _).trans hpP)
  have hp₂ := (le_max_right P₁ _).trans ((le_max_right P₀ _).trans hpP)
  have hc := (hcoef p κ (z ξ j).2 hp₂ hκ ht).2.2.1
  have hreg := projectionRegular_differentiableAt hΩ hb hgraph p κ z ξ hz j x hx
    (hball (Metric.mem_ball_self hd)) hc
  obtain ⟨DU,DV,_hDU,_hDV,_hFixed,hMoving⟩ := hharm p κ hp₀ hκ hp hq n z ξ hz j
    hell hs hvel v hv hball (fun t=>RU t j) (fun t=>RV t j) hR
  let Y := fun t : ℝ=>x+t • W
  have hY : HasDerivAt Y W 0 := by
    simpa only [Y,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add x
  have hY0 : Y 0=x := by simp [Y]
  have hCX := hcell p hp₁ κ hκ hp hq n z ξ hz j hs v x W X hX hX0
  have hCY := hcell p hp₁ κ hκ hp hq n z ξ hz j hs v x W Y hY hY0
  have hQUX := differentiable_same_velocity_curve
    (projectionRegularU hΩ hb hgraph p κ z j) ξ v x W hreg.1 X hX hX0
  have hQVX := differentiable_same_velocity_curve
    (projectionRegularV hΩ hb hgraph p κ z j) ξ v x W hreg.2 X hX hX0
  have hQUY := differentiable_same_velocity_curve
    (projectionRegularU hΩ hb hgraph p κ z j) ξ v x W hreg.1 Y hY hY0
  have hQVY := differentiable_same_velocity_curve
    (projectionRegularV hΩ hb hgraph p κ z j) ξ v x W hreg.2 Y hY hY0
  have hHX := hMoving X W hX (by simpa only [hX0] using hx)
  have hHY := hMoving Y W hY (by simpa only [hY0] using hx)
  simp only [hX0,hY0] at hHX hHY
  have hUX := (hCX.1.add hQUX).sub hHX.1
  have hVX := (hCX.2.add hQVX).sub hHX.2
  have hUY := (hCY.1.add hQUY).sub hHY.1
  have hVY := (hCY.2.add hQVY).sub hHY.2
  have hident (Z : ℝ→Plane) :
      (fun t=>matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) j (Z t)) =
        (fun t=>matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (Z t)+
          projectionRegularU hΩ hb hgraph p κ z j (ξ+t • v,Z t)-RU t j (Z t)) ∧
      (fun t=>matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RV t) j (Z t)) =
        (fun t=>matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (Z t)+
          projectionRegularV hΩ hb hgraph p κ z j (ξ+t • v,Z t)-RV t j (Z t)) := by
    constructor
    · funext t
      exact (matched_projection_regular_identity hΩ hb hgraph p κ hp hq z (ξ+t • v)
        (RU t) (RV t) j (Z t)).1
    · funext t
      exact (matched_projection_regular_identity hΩ hb hgraph p κ hp hq z (ξ+t • v)
        (RU t) (RV t) j (Z t)).2
  constructor
  · rw [(hident X).1,(hident Y).1]
    exact hUX.congr_deriv hUY.deriv.symm
  · rw [(hident X).2,(hident Y).2]
    exact hVX.congr_deriv hVY.deriv.symm

end PlanarArxiv.Construction
