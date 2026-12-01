import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedFamilyForceData
import PaperReducedActualForceLimit
import PaperNonlinearActualFamily

import PaperReducedActualForceZero



set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 5000000

noncomputable section

open Set Filter Metric

open scoped Topology BigOperators BoundedContinuousFunction

open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction

open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen

  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)



theorem actual_matching_reduced_family {N:ℕ} {Ω:Set E}

    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)

    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)

    {k₀ k₁ m l u ρ σ η:ℝ}

    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)

    (hm:2+σ < m) (hρ:0 < ρ) {K:Set (Fin N→E)} (hK:IsCompact K)

    (hsub:K⊆admissibleConfigurations N Ω)

    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)

    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))

    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)

    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)

    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hχ01:∀s,χ s∈Icc (0:ℝ) 1)

    (hcut:∀s,2*ρ ≤ s → χ s=0) :

    ∃H Cg P M Cc C:ℝ,0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧ 0 < C ∧ ∀p:ℝ,P ≤ p →

      ∃a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,

      (∀t:Icc k₀ k₁ × K,∀i:Fin N,

        ‖a.normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ C*Real.log p/p ∧

        (a.force t i=0 ↔ ∀j:Fin 2,a.c t (i,j)=0)) ∧

      ∀t:Icc k₀ k₁ × K,

        canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1=(2*Real.pi*radialB t.1)^2*Real.exp 1 ∧

        0 < canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1 := by

  have hcut3:∀s,3*ρ ≤ s → χ s=0:=fun s hs=>hcut s (by linarith)

  obtain ⟨H,Cg,P₀,M,Cc,hH,hCg,hP₀,hM,hCc,hFamily⟩:=actual_matching_nonlinear_family

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut3

  obtain ⟨P₁,C,hP₁,hC,hLimit⟩:=actual_nonlinear_force_reduced_limit

    (M:=M) (Cc:=Cc) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep

    hσ hσ2 hη hη1 hηm hχb (hχ.of_le (by norm_num)) hnear hM hCc.le

  obtain ⟨P₂,hP₂,hZero⟩:=actual_nonlinear_force_zero_iff_uniform

    (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (K:=K) (C:=max (2*M) Cc)

    hk₀ hk hH hρ hCg.le hCg.le (by linarith : 2 < m) hη

    (le_max_of_le_right hCc.le) (hχ.of_le (by norm_num)) hnear hχ01 hcut

  refine ⟨H,Cg,P₀+P₁+P₂,M,Cc,C,hH,hCg,by positivity,hM,hCc,hC,?_⟩

  intro p hp

  obtain ⟨d,hdp,hdk,hdx,htube,S,z,c,_hSc,hzc,hcc,hpoint,hC1⟩:=hFamily p (by linarith)

  let a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K:={

    d:=d

    hdp:=hdp

    hdk:=hdk

    hdx:=hdx

    htube:=htube

    z:=z

    c:=c

    zContinuous:=hzc

    cContinuous:=hcc

    solution:=fun t=>(hpoint t).2.2.2.2.2.1

    small:=fun t=>(hpoint t).1

    multiplierSmall:=fun t=>(hpoint t).2.2.2.2.2.2.1

    zC1:=fun t=>(hC1 t).1 t

    zC1continuous:=fun t=>(hC1 t).2}

  refine ⟨a,?_,?_⟩

  · intro t i

    constructor

    · have he:=hLimit (d t) (by rw [hdp]; linarith) (z t) (c t)

        (a.solution t) (a.small t) (a.multiplierSmall t) i

      change ‖(p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) •

        nonlinearForce p ((t.1:ℝ)*p) (fun y=>(d t).sumU y+closedDatumExtension (z t).1 y)

          (fun y=>(d t).sumV y+closedDatumExtension (z t).2 y) ((t.2:Fin N→E) i) (3*ρ)-

          canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ _

      simpa only [hdp,hdk,hdx] using he

    · have he:=hZero (d t) (by rw [hdp]; linarith) (hinside (d t).ξ (d t).hξ)

        (hsep (d t).ξ (d t).hξ) (a.toCorrection hχ.continuous t) i

      change nonlinearForce p ((t.1:ℝ)*p) (fun y=>(d t).sumU y+closedDatumExtension (z t).1 y)

          (fun y=>(d t).sumV y+closedDatumExtension (z t).2 y) ((t.2:Fin N→E) i) (3*ρ)=0 ↔

          ∀j:Fin 2,c t (i,j)=0

      simpa only [ActualReducedFamily.toCorrection,closedSolutionCorrection,a,hdp,hdk,hdx] using he

  · intro t

    have ht:0 < (t.1:ℝ):=hk₀.trans_le t.1.property.1

    exact ⟨canonical_outer_coefficients_product ht,

      mul_pos (canonical_outer_coefficients_pos ht).1 (canonical_outer_coefficients_pos ht).2⟩



end PlanarArxiv.Construction

