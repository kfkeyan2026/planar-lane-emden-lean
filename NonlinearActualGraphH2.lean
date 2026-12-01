import NonlinearGraphLocalEnergyH2
import NonlinearExteriorLaplacian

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

/-- The actual nonlinear correction has small boundary graph H2 on any
fixed admissible patch away from its centers. All transformed PDE and
energy witnesses are constructed from the same original solution. -/
theorem actual_nonlinear_exterior_graph_H2 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r)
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
      HasActualW22Bound (graphCutoffProfile Ω τ ηg (closedDatumExtension z.1)) HP (C*a) ∧
      HasActualW22Bound (graphCutoffProfile Ω τ ηg (closedDatumExtension z.2)) HP (C*a) := by
  obtain ⟨P,B,hP,hB,hExt⟩ := actual_nonlinear_exterior_laplacian_small
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hM hCc hr
  obtain ⟨A,hA,hH2⟩ := graph_local_H2_of_original_local_sup hΩ hb hτ hcτ hηg hcηg
    hηb hcηb hζ hcζ hD hDS hDH hsupp hone hζone hdom
  refine ⟨P,A*(M+B),hP,by positivity,?_⟩
  intro d hp hfar z c a F hs hz hc
  obtain ⟨hu,hv,hLap⟩ := hExt d hp z c hs hz hc
  have ha : 0 ≤ a := Real.rpow_nonneg (Real.exp_pos _).le _
  have hsmall : 0 ≤ (M+B)*a := by positivity
  have hAcont : ContinuousOn d.potentialU (closure Ω) :=
    (d.sumV_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hp]))).const_mul d.p
  have hBcont : ContinuousOn d.potentialV (closure Ω) :=
    (d.sumU_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hq]))).const_mul (d.κ*d.p)
  have hQ : Continuous (fun x:E=>∑j,c j*d.testingWeight χ j x) :=
    continuous_finsetSum _ (fun j _=>(translationTestingWeight_continuous hχ.continuous _ _ _).const_mul (c j))
  have hgen (f v : E→ℝ) (hf : ContinuousOn f (closure Ω))
      (hv : ContDiffOn ℝ 2 v Ω) (hPv : IsH01Poisson Ω f v)
      (hval : ∀x∈Ω,|v x| ≤ (M+B)*a)
      (hlap : ∀x∈Ω∩tsupport ζ,|Laplacian.laplacian v x| ≤ (M+B)*a) :
      HasActualW22Bound (graphCutoffProfile Ω τ ηg v) HP (A*(M+B)*a) := by
    let ff:=closedDatumExtension (closedContinuousDatum hb f hf)
    have he : EqOn f ff Ω := by
      intro x hx
      rw [show ff x=closedContinuousDatum hb f hf ⟨x,subset_closure hx⟩ from
        closedDatumExtension_apply _ x (subset_closure hx)]
      rfl
    have hPff := isH01Poisson_source_congr hΩ hPv he
    have hpoint:=poisson_pointwise_of_C2_representative hΩ (hf.mono subset_closure) hPv hv EventuallyEq.rfl
    have hff (x : E) (hx : x∈Ω∩tsupport ζ) : |ff x| ≤ (M+B)*a := by
      rw [←he hx.1,←(hpoint x hx.1).1,abs_neg]
      exact hlap x hx
    have hh := hH2 ff v ff.continuous hPff ((M+B)*a) hsmall hval hff
    simpa only [mul_assoc] using hh
  have hvalU (x : E) (_hx : x∈Ω) : |closedDatumExtension z.1 x| ≤ (M+B)*a := by
    have hh : |closedDatumExtension z.1 x| ≤ M*a :=
      ((closedDatumExtension z.1).norm_coe_le_norm x).trans
        (by rw [closedDatumExtension_norm]; exact (norm_fst_le z).trans hz)
    nlinarith
  have hvalV (x : E) (_hx : x∈Ω) : |closedDatumExtension z.2 x| ≤ (M+B)*a := by
    have hh : |closedDatumExtension z.2 x| ≤ M*a :=
      ((closedDatumExtension z.2).norm_coe_le_norm x).trans
        (by rw [closedDatumExtension_norm]; exact (norm_snd_le z).trans hz)
    nlinarith
  have hboundU (x : E) (hx : x∈Ω∩tsupport ζ) :
      |Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) x| ≤ (M+B)*a := by
    have hh:=hLap x hx.1 (hfar x hx)
    nlinarith [abs_nonneg (closedDatumExtension z.1 x),abs_nonneg (closedDatumExtension z.2 x),
      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) x)]
  have hboundV (x : E) (hx : x∈Ω∩tsupport ζ) :
      |Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) x| ≤ (M+B)*a := by
    have hh:=hLap x hx.1 (hfar x hx)
    nlinarith [abs_nonneg (closedDatumExtension z.1 x),abs_nonneg (closedDatumExtension z.2 x),
      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) x)]
  exact ⟨hgen _ _ ((hAcont.mul hs.hv).add
      ((closedDatumExtension F.1).continuous.continuousOn.add hQ.continuousOn)) hu hs.hPu hvalU hboundU,
    hgen _ _ ((hBcont.mul hs.hu).add
      ((closedDatumExtension F.2).continuous.continuousOn.add hQ.continuousOn)) hv hs.hPv hvalV hboundV⟩

end RadialPower.NonlinearFixedPoint
