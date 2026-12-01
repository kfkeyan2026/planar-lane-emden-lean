import NonlinearGraphFullyLocalH2
import NonlinearCorrectedExteriorData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
  ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The SAME actual corrected projected sums have uniform O(1/p) H2 on
every fixed admissible boundary graph patch away from the centers.
Only the original solution and cutoff geometry are inputs: the local
value/source bounds, energy witnesses and transformed equation are derived. -/
theorem actual_corrected_exterior_graph_H2 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hη : 0 < η)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : Continuous χ)
    (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r)
    {τ : ℝ→ℝ} (hτ : ContDiff ℝ 2 τ) (hcτ : HasCompactSupport τ)
    {ηg ηb ζ : E→ℝ} (hηg : ContDiff ℝ (⊤ : ℕ∞) ηg) (hcηg : HasCompactSupport ηg)
    (hηb : ContDiff ℝ 1 ηb) (hcηb : HasCompactSupport ηb)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {D : Set E} (hD : IsOpen D) (hDS : D⊆euclideanGraphLift τ ⁻¹' Ω) (hDH : D⊆HP)
    (hsupp : tsupport ηg∩HP⊆D) (hone : EqOn ηb (fun _=>1) D)
    (hζone : ∀x∈tsupport ηb,ζ (euclideanGraphLift τ x)=1)
    (hdom : ∀x∈tsupport ηg,x∈euclideanGraphLift τ ⁻¹' Ω↔x∈HP) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      (∀x∈Ω∩tsupport ζ,∀i,r ≤ ‖x-d.ξ i‖)→
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c : Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c→
      ‖z‖ ≤ M*a→(∑j,|c j|) ≤ Cc*a/d.p→
      HasActualW22Bound (graphCutoffProfile Ω τ ηg
        (fun x=>d.sumU x+closedDatumExtension z.1 x)) HP (C/d.p) ∧
      HasActualW22Bound (graphCutoffProfile Ω τ ηg
        (fun x=>d.sumV x+closedDatumExtension z.2 x)) HP (C/d.p) := by
  obtain ⟨P,B,hP,hB,hExt⟩ := actual_corrected_exterior_value_source_bound
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hK hinside hσ hσ2 hη hχb hM hCc hr
  obtain ⟨A,hA,hH2⟩ := graph_local_H2_of_fully_local_sup hΩ hb hτ hcτ hηg hcηg
    hηb hcηb hζ hcζ hD hDS hDH hsupp hone hζone hdom
  refine ⟨P,A*B,hP,mul_pos hA hB,?_⟩
  intro d hp hfar z c a F hs hz hc
  let U:=fun x:E=>d.sumU x+closedDatumExtension z.1 x
  let V:=fun x:E=>d.sumV x+closedDatumExtension z.2 x
  let Q:=fun x:E=>∑j,c j*d.testingWeight χ j x
  let fU:=fun x:E=>(max (V x) 0)^d.p+Q x
  let fV:=fun x:E=>(max (U x) 0)^(d.κ*d.p)+Q x
  have hp0 : 0 < d.p := by linarith [d.hp]
  have hab : 0 ≤ B/d.p := div_nonneg hB.le hp0.le
  obtain ⟨hPU,hPV,hU,hV,_hU0,_hV0⟩ := actual_closed_fixed_point_poisson hΩ hb hgraph d hχ z c hs
  have hQ : Continuous Q := continuous_finsetSum _
    (fun j _=>(translationTestingWeight_continuous hχ _ _ _).const_mul (c j))
  have hVmax : ContinuousOn (fun x=>max (V x) 0) (closure Ω) :=
    fun x hx=>(hV.continuousOn x hx).max continuousWithinAt_const
  have hUmax : ContinuousOn (fun x=>max (U x) 0) (closure Ω) :=
    fun x hx=>(hU.continuousOn x hx).max continuousWithinAt_const
  have hFU : ContinuousOn fU (closure Ω) :=
    (hVmax.rpow_const
      (fun _ _=>Or.inr (by linarith [d.hp]))).add hQ.continuousOn
  have hFV : ContinuousOn fV (closure Ω) :=
    (hUmax.rpow_const
      (fun _ _=>Or.inr (by linarith [d.hq]))).add hQ.continuousOn
  have hlocal (x:E) (hx:x∈Ω∩tsupport ζ) :
      |U x|+|V x|+|fU x|+|fV x| ≤ B/d.p :=
    hExt d hp z c hz hc x (subset_closure hx.1) (hfar x hx)
  have hgen (f v : E→ℝ) (hf : ContinuousOn f (closure Ω))
      (hPv : IsH01Poisson Ω f v)
      (hval : ∀x∈Ω∩tsupport ζ,|v x| ≤ B/d.p)
      (hsource : ∀x∈Ω∩tsupport ζ,|f x| ≤ B/d.p) :
      HasActualW22Bound (graphCutoffProfile Ω τ ηg v) HP (A*B/d.p) := by
    let ff:=closedDatumExtension (closedContinuousDatum hb f hf)
    have he : EqOn f ff Ω := by
      intro x hx
      rw [show ff x=closedContinuousDatum hb f hf ⟨x,subset_closure hx⟩ from
        closedDatumExtension_apply _ x (subset_closure hx)]
      rfl
    have hPff := isH01Poisson_source_congr hΩ hPv he
    have hff (x : E) (hx : x∈Ω∩tsupport ζ) : |ff x| ≤ B/d.p := by
      rw [←he hx.1]
      exact hsource x hx
    have hh := hH2 ff v ff.continuous hPff (B/d.p) hab hval hff
    simpa only [mul_div_assoc] using hh
  refine ⟨hgen fU U hFU hPU ?_ ?_,hgen fV V hFV hPV ?_ ?_⟩
  · intro x hx
    linarith [hlocal x hx,abs_nonneg (V x),abs_nonneg (fU x),abs_nonneg (fV x)]
  · intro x hx
    linarith [hlocal x hx,abs_nonneg (U x),abs_nonneg (V x),abs_nonneg (fV x)]
  · intro x hx
    linarith [hlocal x hx,abs_nonneg (U x),abs_nonneg (fU x),abs_nonneg (fV x)]
  · intro x hx
    linarith [hlocal x hx,abs_nonneg (U x),abs_nonneg (V x),abs_nonneg (fU x)]

end RadialPower.NonlinearFixedPoint
