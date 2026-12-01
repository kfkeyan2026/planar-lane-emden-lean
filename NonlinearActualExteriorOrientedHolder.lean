import NonlinearExteriorOrientedSourceW22
import NonlinearCorrectionOrientedHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Full actual exterior oriented boundary estimate for the same correction.
All source W22, graph H2, variational equations, and classical representative
identifications are supplied internally from the original nonlinear solution. -/
theorem actual_nonlinear_exterior_oriented_holder {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r)
    (e : E≃ₗᵢ[ℝ]E) (b : E)
    {τ : ℝ→ℝ} (hτ : ContDiff ℝ 4 τ) (hcτ : HasCompactSupport τ)
    {ηg ηb ζ : E→ℝ} (hηg : ContDiff ℝ (⊤ : ℕ∞) ηg) (hcηg : HasCompactSupport ηg)
    (hηb : ContDiff ℝ 1 ηb) (hcηb : HasCompactSupport ηb)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {D : Set E} (hD : IsOpen D)
    (hDS : D⊆euclideanGraphLift τ ⁻¹' ((Rigid.chart e b)⁻¹'Ω)) (hDH : D⊆HP)
    (hsupp : tsupport ηg∩HP⊆D) (hone : EqOn ηb (fun _=>1) D)
    (hζone : ∀x∈tsupport ηb,ζ (euclideanGraphLift τ x)=1)
    (hdom : ∀x∈tsupport ηg,
      x∈euclideanGraphLift τ ⁻¹' ((Rigid.chart e b)⁻¹'Ω)↔x∈HP)
    {θ:Fin 3 → E → ℝ} (hθ:∀i,ContDiff ℝ (⊤:ℕ∞) (θ i))
    (hcθ:∀i,HasCompactSupport (θ i))
    {Dcut:Fin 3 → Set E} (hDc:∀i,IsOpen (Dcut i))
    (hDcS:∀i,Dcut i⊆euclideanGraphLift τ ⁻¹'((Rigid.chart e b) ⁻¹'Ω))
    (hDcH:∀i,Dcut i⊆HP) (hsc:∀i,tsupport (θ i)∩HP⊆Dcut i)
    (h01:EqOn (θ 0) (fun _=>1) (Dcut 1)) (h12:EqOn (θ 1) (fun _=>1) (Dcut 2))
    (hg0:EqOn ηg (fun _=>1) (Dcut 0))
    (hdomc:∀i,∀x∈tsupport (θ i),x∈euclideanGraphLift τ ⁻¹'((Rigid.chart e b) ⁻¹'Ω)↔x∈HP)
    {q s:ℝ}{center:E} (hq:2<q) (hcenter:0 ≤ center 1) (hs:0<s)
    (hθone:EqOn (θ 2) (fun _=>1) (ball center s∩HP)) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      (∀x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ,
        ∀i,r ≤ ‖Rigid.chart e b x-d.ξ i‖)→
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c : Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c→
      ‖z‖ ≤ M*a→(∑j,|c j|) ≤ Cc*a/d.p→
      ClassicalHalfBallC2Bound q center s
        (((closedDatumExtension z.1:E → ℝ)∘Rigid.chart e b)∘euclideanGraphLift τ) (C*a) ∧
      ClassicalHalfBallC2Bound q center s
        (((closedDatumExtension z.2:E → ℝ)∘Rigid.chart e b)∘euclideanGraphLift τ) (C*a) := by
  obtain ⟨PS,CS,hPS,hCS,hSource⟩:=actual_exterior_oriented_correction_source_replacements
    hΩ hb hgraph e b hJ hk₀ hk (by linarith) hρ hH hK hinside hσ.le hσ2 hη
    (by linarith) hχb hχ hnear hM hCc hr (hτ.of_le (by norm_num)) hcτ
    hηg hcηg hηb hcηb hζ hcζ hD hDS hDH hsupp hone hζone hdom
  obtain ⟨PB,CB,hPB,hCB,hBase⟩:=actual_nonlinear_exterior_oriented_graph_H2
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb (hχ.of_le (by norm_num)) hnear hM hCc hr e b (hτ.of_le (by norm_num)) hcτ
    hηg hcηg hηb hcηb hζ hcζ hD hDS hDH hsupp hone hζone hdom
  obtain ⟨CH,hCH,hHolder⟩:=actual_correction_oriented_graph_replacement_holder_uniform
    e b hτ hcτ hθ hcθ hq hcenter hs hθone
  refine ⟨PS+PB,CH*(CS+CB),by positivity,by positivity,?_⟩
  intro d hp hfar z c a F hsol hz hc
  obtain ⟨RU,RV,hRU,hRV,hRep⟩:=hSource d (by linarith) hfar z c hsol hz hc
  obtain ⟨hu,hv⟩:=hBase d (by linarith) hfar z c hsol hz hc
  have hfrom1 (x:E)(hx:x∈Dcut 1):x∈Dcut 0:=
    hsc 0 ⟨subset_closure (by show θ 0 x≠0;rw [h01 hx];norm_num),hDcH 1 hx⟩
  have hfrom2 (x:E)(hx:x∈Dcut 2):x∈Dcut 0:=
    hfrom1 x (hsc 1 ⟨subset_closure (by show θ 1 x≠0;rw [h12 hx];norm_num),hDcH 2 hx⟩)
  have hinside0 (i:Fin 3)(y:E)(hy:y∈tsupport (θ i)∩HP):y∈Dcut 0:=by
    fin_cases i
    · exact hsc 0 hy
    · exact hfrom1 y (hsc 1 hy)
    · exact hfrom2 y (hsc 2 hy)
  have hfarcut (i:Fin 3)(y:E)(hy:y∈tsupport (θ i)∩HP):
      ∀j,r ≤ ‖Rigid.chart e b (euclideanGraphLift τ y)-d.ξ j‖:=by
    have hgy:ηg y=1:=hg0 (hinside0 i y hy)
    have hys:y∈tsupport ηg:=subset_closure (by show ηg y≠0;rw [hgy];norm_num)
    have hyD:=hsupp ⟨hys,hy.2⟩
    have hyb:y∈tsupport ηb:=subset_closure (by show ηb y≠0;rw [hone hyD];norm_num)
    have hyζ:euclideanGraphLift τ y∈tsupport ζ:=subset_closure (by
      show ζ (euclideanGraphLift τ y)≠0
      rw [hζone y hyb]
      norm_num)
    exact hfar _ ⟨hDS hyD,hyζ⟩
  obtain ⟨hU,hV⟩:=hHolder hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K d χ hχ.continuous
    z c hsol Dcut hDc hDcS hDcH hsc h01 h12 hdomc ηg hg0 RU RV (CS*a) (CB*a)
    hu hv hRU hRV
    (fun i y hy=>(hRep y hy.2 (hg0 (hinside0 i y hy)) (hfarcut i y hy)).1)
    (fun i y hy=>(hRep y hy.2 (hg0 (hinside0 i y hy)) (hfarcut i y hy)).2)
  have he:CH*(CS*a+CB*a)=CH*(CS+CB)*a:=by ring
  exact ⟨he ▸ hU,he ▸ hV⟩

end RadialPower.NonlinearFixedPoint
