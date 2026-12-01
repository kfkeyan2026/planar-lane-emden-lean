import NonlinearCorrectedGraphH2
import NonlinearActualGraphH2
import ProjectionRigidBoundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

namespace RadialPower.NonlinearFixedPoint

open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity ProjectionBoundaryGeometry

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem actual_corrected_exterior_oriented_graph_H2 {N : ℕ} {Ω : Set E}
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
    (e : E≃ₗᵢ[ℝ]E) (b : E)
    {τ : ℝ→ℝ} (hτ : ContDiff ℝ 2 τ) (hcτ : HasCompactSupport τ)
    {ηg ηb ζ : E→ℝ} (hηg : ContDiff ℝ (⊤ : ℕ∞) ηg) (hcηg : HasCompactSupport ηg)
    (hηb : ContDiff ℝ 1 ηb) (hcηb : HasCompactSupport ηb)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {D : Set E} (hD : IsOpen D)
    (hDS : D⊆euclideanGraphLift τ ⁻¹' ((Rigid.chart e b)⁻¹'Ω)) (hDH : D⊆HP)
    (hsupp : tsupport ηg∩HP⊆D) (hone : EqOn ηb (fun _=>1) D)
    (hζone : ∀x∈tsupport ηb,ζ (euclideanGraphLift τ x)=1)
    (hdom : ∀x∈tsupport ηg,
      x∈euclideanGraphLift τ ⁻¹' ((Rigid.chart e b)⁻¹'Ω)↔x∈HP) :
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
      HasActualW22Bound (graphCutoffProfile ((Rigid.chart e b)⁻¹'Ω) τ ηg
        ((fun physicalx=>d.sumU physicalx+closedDatumExtension z.1 physicalx)∘Rigid.chart e b))
        HP (C/d.p) ∧
      HasActualW22Bound (graphCutoffProfile ((Rigid.chart e b)⁻¹'Ω) τ ηg
        ((fun physicalx=>d.sumV physicalx+closedDatumExtension z.2 physicalx)∘Rigid.chart e b))
        HP (C/d.p) := by
  obtain ⟨P,B,hP,hB,hExt⟩ := actual_corrected_exterior_value_source_bound
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hK hinside hσ hσ2 hη hχb hM hCc hr
  have hSopen : IsOpen ((Rigid.chart e b)⁻¹'Ω) :=
    hΩ.preimage (Rigid.chart e b).continuous
  have hSbounded : Bornology.IsBounded ((Rigid.chart e b)⁻¹'Ω) :=
    Rigid.chart_preimage_bounded e b hb
  obtain ⟨A,hA,hH2⟩ := graph_local_H2_of_fully_local_sup
    hSopen hSbounded hτ hcτ hηg hcηg hηb hcηb hζ hcζ
    hD hDS hDH hsupp hone hζone hdom
  refine ⟨P,A*B,hP,mul_pos hA hB,?_⟩
  intro d hp hfar z c a F hs hz hc
  let U := fun x : E => d.sumU x+closedDatumExtension z.1 x
  let V := fun x : E => d.sumV x+closedDatumExtension z.2 x
  let Q := fun x : E => ∑j,c j*d.testingWeight χ j x
  let fU := fun x : E => (max (V x) 0)^d.p+Q x
  let fV := fun x : E => (max (U x) 0)^(d.κ*d.p)+Q x
  have hp0 : 0 < d.p := by linarith [d.hp]
  have hab : 0 ≤ B/d.p := div_nonneg hB.le hp0.le
  obtain ⟨hPU,hPV,hU,hV,_hU0,_hV0⟩ :=
    actual_closed_fixed_point_poisson hΩ hb hgraph d hχ z c hs
  have hQ : Continuous Q := continuous_finsetSum _
    (fun j _ => (translationTestingWeight_continuous hχ _ _ _).const_mul (c j))
  have hVmax : ContinuousOn (fun x=>max (V x) 0) (closure Ω) :=
    fun x hx => (hV.continuousOn x hx).max continuousWithinAt_const
  have hUmax : ContinuousOn (fun x=>max (U x) 0) (closure Ω) :=
    fun x hx => (hU.continuousOn x hx).max continuousWithinAt_const
  have hFU : ContinuousOn fU (closure Ω) :=
    (hVmax.rpow_const
      (fun _ _ => Or.inr (by linarith [d.hp]))).add hQ.continuousOn
  have hFV : ContinuousOn fV (closure Ω) :=
    (hUmax.rpow_const
      (fun _ _ => Or.inr (by linarith [d.hq]))).add hQ.continuousOn
  have hlocal (x : E) (hx : x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ) :
      |U (Rigid.chart e b x)|+|V (Rigid.chart e b x)|+
        |fU (Rigid.chart e b x)|+|fV (Rigid.chart e b x)| ≤ B/d.p :=
    hExt d hp z c hz hc (Rigid.chart e b x) (subset_closure hx.1) (hfar x hx)
  have hgen (f v : E→ℝ) (hf : ContinuousOn f (closure Ω))
      (hPv : IsH01Poisson Ω f v)
      (hval : ∀x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ,
        |v (Rigid.chart e b x)| ≤ B/d.p)
      (hsource : ∀x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ,
        |f (Rigid.chart e b x)| ≤ B/d.p) :
      HasActualW22Bound
        (graphCutoffProfile ((Rigid.chart e b)⁻¹'Ω) τ ηg (v∘Rigid.chart e b))
        HP (A*B/d.p) := by
    let ff := closedDatumExtension (closedContinuousDatum hb f hf)
    have he : EqOn f ff Ω := by
      intro x hx
      rw [show ff x=closedContinuousDatum hb f hf ⟨x,subset_closure hx⟩ from
        closedDatumExtension_apply _ x (subset_closure hx)]
      rfl
    have hPff : IsH01Poisson Ω ff v :=
      isH01Poisson_source_congr hΩ hPv he
    have hPchart : IsH01Poisson ((Rigid.chart e b)⁻¹'Ω)
        (ff∘Rigid.chart e b) (v∘Rigid.chart e b) :=
      Rigid.isH01Poisson_comp_chart e b hΩ hPff
    have hff (x : E) (hx : x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ) :
        |(ff∘Rigid.chart e b) x| ≤ B/d.p := by
      change |ff (Rigid.chart e b x)| ≤ B/d.p
      rw [←he hx.1]
      exact hsource x hx
    have hh := hH2 (ff∘Rigid.chart e b) (v∘Rigid.chart e b)
      (ff.continuous.comp (Rigid.chart e b).continuous)
      hPchart (B/d.p) hab hval hff
    simpa only [mul_div_assoc] using hh
  refine ⟨hgen fU U hFU hPU ?_ ?_,hgen fV V hFV hPV ?_ ?_⟩
  · intro x hx
    linarith [hlocal x hx,abs_nonneg (V (Rigid.chart e b x)),
      abs_nonneg (fU (Rigid.chart e b x)),abs_nonneg (fV (Rigid.chart e b x))]
  · intro x hx
    linarith [hlocal x hx,abs_nonneg (U (Rigid.chart e b x)),
      abs_nonneg (V (Rigid.chart e b x)),abs_nonneg (fV (Rigid.chart e b x))]
  · intro x hx
    linarith [hlocal x hx,abs_nonneg (U (Rigid.chart e b x)),
      abs_nonneg (fU (Rigid.chart e b x)),abs_nonneg (fV (Rigid.chart e b x))]
  · intro x hx
    linarith [hlocal x hx,abs_nonneg (U (Rigid.chart e b x)),
      abs_nonneg (V (Rigid.chart e b x)),abs_nonneg (fU (Rigid.chart e b x))]

theorem actual_nonlinear_exterior_oriented_graph_H2 {N : ℕ} {Ω : Set E}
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
    (e : E≃ₗᵢ[ℝ]E) (b : E)
    {τ : ℝ→ℝ} (hτ : ContDiff ℝ 2 τ) (hcτ : HasCompactSupport τ)
    {ηg ηb ζ : E→ℝ} (hηg : ContDiff ℝ (⊤ : ℕ∞) ηg) (hcηg : HasCompactSupport ηg)
    (hηb : ContDiff ℝ 1 ηb) (hcηb : HasCompactSupport ηb)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ)
    {D : Set E} (hD : IsOpen D)
    (hDS : D⊆euclideanGraphLift τ ⁻¹' ((Rigid.chart e b)⁻¹'Ω)) (hDH : D⊆HP)
    (hsupp : tsupport ηg∩HP⊆D) (hone : EqOn ηb (fun _=>1) D)
    (hζone : ∀x∈tsupport ηb,ζ (euclideanGraphLift τ x)=1)
    (hdom : ∀x∈tsupport ηg,
      x∈euclideanGraphLift τ ⁻¹' ((Rigid.chart e b)⁻¹'Ω)↔x∈HP) :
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
      HasActualW22Bound (graphCutoffProfile ((Rigid.chart e b)⁻¹'Ω) τ ηg
        ((closedDatumExtension z.1 : E→ℝ)∘Rigid.chart e b)) HP (C*a) ∧
      HasActualW22Bound (graphCutoffProfile ((Rigid.chart e b)⁻¹'Ω) τ ηg
        ((closedDatumExtension z.2 : E→ℝ)∘Rigid.chart e b)) HP (C*a) := by
  obtain ⟨P,B,hP,hB,hExt⟩ := actual_nonlinear_exterior_laplacian_small
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hM hCc hr
  have hSopen : IsOpen ((Rigid.chart e b)⁻¹'Ω) :=
    hΩ.preimage (Rigid.chart e b).continuous
  have hSbounded : Bornology.IsBounded ((Rigid.chart e b)⁻¹'Ω) :=
    Rigid.chart_preimage_bounded e b hb
  obtain ⟨A,hA,hH2⟩ := graph_local_H2_of_original_local_sup
    hSopen hSbounded hτ hcτ hηg hcηg hηb hcηb hζ hcζ
    hD hDS hDH hsupp hone hζone hdom
  refine ⟨P,A*(M+B),hP,by positivity,?_⟩
  intro d hp hfar z c a F hs hz hc
  obtain ⟨hu,hv,hLap⟩ := hExt d hp z c hs hz hc
  have ha : 0 ≤ a := Real.rpow_nonneg (Real.exp_pos _).le _
  have hsmall : 0 ≤ (M+B)*a := by positivity
  have hAcont : ContinuousOn d.potentialU (closure Ω) :=
    (d.sumV_continuous.rpow_const
      (fun _ _ => Or.inr (by linarith [d.hp]))).const_mul d.p
  have hBcont : ContinuousOn d.potentialV (closure Ω) :=
    (d.sumU_continuous.rpow_const
      (fun _ _ => Or.inr (by linarith [d.hq]))).const_mul (d.κ*d.p)
  have hQ : Continuous (fun x : E => ∑j,c j*d.testingWeight χ j x) :=
    continuous_finsetSum _
      (fun j _ => (translationTestingWeight_continuous hχ.continuous _ _ _).const_mul (c j))
  have hgen (f v : E→ℝ) (hf : ContinuousOn f (closure Ω))
      (hv : ContDiffOn ℝ 2 v Ω) (hPv : IsH01Poisson Ω f v)
      (hval : ∀x∈Ω,|v x| ≤ (M+B)*a)
      (hlap : ∀x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ,
        |Laplacian.laplacian v (Rigid.chart e b x)| ≤ (M+B)*a) :
      HasActualW22Bound
        (graphCutoffProfile ((Rigid.chart e b)⁻¹'Ω) τ ηg (v∘Rigid.chart e b))
        HP (A*(M+B)*a) := by
    let ff := closedDatumExtension (closedContinuousDatum hb f hf)
    have he : EqOn f ff Ω := by
      intro x hx
      rw [show ff x=closedContinuousDatum hb f hf ⟨x,subset_closure hx⟩ from
        closedDatumExtension_apply _ x (subset_closure hx)]
      rfl
    have hPff : IsH01Poisson Ω ff v :=
      isH01Poisson_source_congr hΩ hPv he
    have hPchart : IsH01Poisson ((Rigid.chart e b)⁻¹'Ω)
        (ff∘Rigid.chart e b) (v∘Rigid.chart e b) :=
      Rigid.isH01Poisson_comp_chart e b hΩ hPff
    have hpoint := poisson_pointwise_of_C2_representative
      hΩ (hf.mono subset_closure) hPv hv EventuallyEq.rfl
    have hff (x : E) (hx : x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ) :
        |(ff∘Rigid.chart e b) x| ≤ (M+B)*a := by
      change |ff (Rigid.chart e b x)| ≤ (M+B)*a
      rw [←he hx.1,←(hpoint (Rigid.chart e b x) hx.1).1,abs_neg]
      exact hlap x hx
    have hvalChart (x : E) (hx : x∈((Rigid.chart e b)⁻¹'Ω)) :
        |(v∘Rigid.chart e b) x| ≤ (M+B)*a :=
      hval (Rigid.chart e b x) hx
    have hh := hH2 (ff∘Rigid.chart e b) (v∘Rigid.chart e b)
      (ff.continuous.comp (Rigid.chart e b).continuous)
      hPchart ((M+B)*a) hsmall hvalChart hff
    simpa only [mul_assoc] using hh
  have hvalU (x : E) (_hx : x∈Ω) :
      |closedDatumExtension z.1 x| ≤ (M+B)*a := by
    have hh : |closedDatumExtension z.1 x| ≤ M*a :=
      ((closedDatumExtension z.1).norm_coe_le_norm x).trans
        (by rw [closedDatumExtension_norm]; exact (norm_fst_le z).trans hz)
    nlinarith
  have hvalV (x : E) (_hx : x∈Ω) :
      |closedDatumExtension z.2 x| ≤ (M+B)*a := by
    have hh : |closedDatumExtension z.2 x| ≤ M*a :=
      ((closedDatumExtension z.2).norm_coe_le_norm x).trans
        (by rw [closedDatumExtension_norm]; exact (norm_snd_le z).trans hz)
    nlinarith
  have hboundU (x : E) (hx : x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ) :
      |Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ)
        (Rigid.chart e b x)| ≤ (M+B)*a := by
    have hh := hLap (Rigid.chart e b x) hx.1 (hfar x hx)
    nlinarith [abs_nonneg (closedDatumExtension z.1 (Rigid.chart e b x)),
      abs_nonneg (closedDatumExtension z.2 (Rigid.chart e b x)),
      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ)
        (Rigid.chart e b x))]
  have hboundV (x : E) (hx : x∈((Rigid.chart e b)⁻¹'Ω)∩tsupport ζ) :
      |Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ)
        (Rigid.chart e b x)| ≤ (M+B)*a := by
    have hh := hLap (Rigid.chart e b x) hx.1 (hfar x hx)
    nlinarith [abs_nonneg (closedDatumExtension z.1 (Rigid.chart e b x)),
      abs_nonneg (closedDatumExtension z.2 (Rigid.chart e b x)),
      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ)
        (Rigid.chart e b x))]
  exact ⟨hgen _ _ ((hAcont.mul hs.hv).add
      ((closedDatumExtension F.1).continuous.continuousOn.add hQ.continuousOn))
      hu hs.hPu hvalU hboundU,
    hgen _ _ ((hBcont.mul hs.hu).add
      ((closedDatumExtension F.2).continuous.continuousOn.add hQ.continuousOn))
      hv hs.hPv hvalV hboundV⟩

end RadialPower.NonlinearFixedPoint
