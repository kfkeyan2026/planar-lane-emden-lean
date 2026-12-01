import NonlinearActualCorrectedFamily
import NonlinearActualAnnularGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ENNReal
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear LinearInverse ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The fully constructed matching/correction family satisfies the literal
annular gradient estimate, with one constant before all p and parameters.
The same correction records retain their genuine equations, smallness,
orthogonality, trace, interior C2, lower Sobolev exponents and C1 parameter
continuity. No correction, solution or target gradient bound is input. -/
theorem actual_matching_annular_family {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃H Cg P C G:ℝ,0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < C ∧ 0 < G ∧ ∀p:ℝ,P ≤ p →
      ∃d:(Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
      (∀t,(d t).p=p) ∧ (∀t,(d t).κ=t.1) ∧ (∀t,(d t).ξ=t.2) ∧
      (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
      ∃a:∀t:Icc k₀ k₁ × K,ActualNonlinearCorrection (d t) χ η C,
      Continuous (fun t=>(a t).c) ∧
      (∀t,ContDiffOn ℝ 2 (a t).φ Ω ∧ ContDiffOn ℝ 2 (a t).ψ Ω) ∧
      (∀t,∀q:ℝ≥0∞,1 ≤ q → q ≤ 2 →
        MemWkp 2 q (fun x=>(d t).sumU x+(a t).φ x) Ω ∧
        MemWkp 2 q (fun x=>(d t).sumV x+(a t).ψ x) Ω) ∧
      (∀t₀:Icc k₀ k₁ × K,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
        |(a t).φ x-(a t₀).φ x|+
        ‖fderivWithin ℝ (a t).φ (closure Ω) x-fderivWithin ℝ (a t₀).φ (closure Ω) x‖+
        (|(a t).ψ x-(a t₀).ψ x|+
        ‖fderivWithin ℝ (a t).ψ (closure Ω) x-fderivWithin ℝ (a t₀).ψ (closure Ω) x‖)<ε) ∧
      ∀t,∀i,∀x:E,0 < ‖x-(d t).ξ i‖ → ‖x-(d t).ξ i‖ ≤ ρ →
        ‖x-(d t).ξ i‖*(‖fderiv ℝ (a t).φ x‖+‖fderiv ℝ (a t).ψ x‖) ≤
          G*(Real.exp (-(p*concentrationRate t.1)))^η := by
  obtain ⟨H,Cg,P,M,C,hH,hCg,hP,hM,hC,hMain⟩:=actual_matching_nonlinear_family
    hΩ hb hgraph hJ hk₀ hk hm hρ hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨PA,G,hPA,hG,hAnn⟩:=actual_nonlinear_annular_gradient
    (H:=H) (Cg:=Cg) (Cr:=Cg) (M:=M) (Cc:=C)
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb (hχ.of_le (by norm_num)) hnear hM hC.le
  refine ⟨H,Cg,P+PA,max (2*M) C,G,hH,hCg,by positivity,
    hC.trans_le (le_max_right _ _),hG,?_⟩
  intro p hp
  obtain ⟨d,hdp,hdk,hdx,htube,S,z,c,_hSc,_hzc,hcc,hpoint,hC1⟩:=hMain p (by linarith)
  have hs (t:Icc k₀ k₁ × K):
      let F:=-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
        (d t).hp (d t).hq (d t).closedV (d t).closedU (z t)
      (d t).Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) (c t):=
    (hpoint t).2.2.2.2.2.1
  have hz (t:Icc k₀ k₁ × K):‖(z t).1‖+‖(z t).2‖ ≤
      max (2*M) C*(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η:=
    (hpoint t).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Real.exp_pos _).le _))
  have hc (t:Icc k₀ k₁ × K):(∑j,|c t j|) ≤
      max (2*M) C*(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η/(d t).p:=
    (hpoint t).2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Real.exp_pos _).le _))
      (by linarith [(d t).hp]))
  let a (t:Icc k₀ k₁ × K):ActualNonlinearCorrection (d t) χ η (max (2*M) C):=
    closedSolutionCorrection (d t) hχ.continuous (z t) (c t) (hs t) (hz t) (hc t)
  refine ⟨d,hdp,hdk,hdx,htube,a,hcc,?_,?_,?_,?_⟩
  · exact fun t=>actual_nonlinear_correction_interior_C2 (hχ.of_le (by norm_num)) hnear (a t)
  · exact fun t q hq hq2=>actual_nonlinear_correction_memWkp_lower hχ.continuous (a t) hq hq2
  · exact fun t₀=>(hC1 t₀).2
  · intro t i x hx0 hxρ
    have ht:PA ≤ (d t).p:=by rw [hdp t]; linarith
    have hh:=hAnn (d t) ht (z t) (c t) (hs t)
      (hpoint t).1 (hpoint t).2.2.2.2.2.2.1 i x hx0 hxρ
    change ‖x-(d t).ξ i‖*(‖fderiv ℝ (closedDatumExtension (z t).1 : E→ℝ) x‖+
      ‖fderiv ℝ (closedDatumExtension (z t).2 : E→ℝ) x‖) ≤ _
    simpa only [hdp t,hdk t] using hh

end RadialPower.NonlinearFixedPoint
