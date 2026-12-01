import FirstCorrectionOriginalStatement
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperFirstCorrectionActualFirstEndpoint
import PaperFirstCorrectionSameSingleFamily
import PaperFirstCorrectionOriginalZeroFamily
import ConstructionParameterSelection
import PaperFirstCorrectionActualZeroSelection
import PaperFirstCorrectionActualZeroAPI
import PaperUniqueReducedZeroNeighborhood
import UniqueReducedZeroTransportCutoff
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen LinearInverse ProjectionCell Geometric NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Complete original center first-correction corollary. The construction,
actual normalized force, selected zero, original multipliers, and both
asymptotic conclusions all concern one and the same family. Constants
and the threshold precede both p and kappa. -/
theorem actual_original_center_first_correction_with_parameters {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hσ:0<σ) (hσ2:σ≤2)
    (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P Ccorr C B b D Cf Cs:ℝ,
      0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧ 0<B ∧ 0<b ∧ 0<D ∧ 0<Cf ∧ 0<Cs ∧
      IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
      ξstar∈interior (closedBall ξstar R) ∧ closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      ContDiff ℝ ∞ χ ∧ (∀s,|χ s|≤1) ∧
      (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      (N=1 → ∀i:Fin N,DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξstar i)=0) ∧
      ∃A:(p:ℝ)→P≤p→ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ
          (closedBall ξstar R),
      ∃Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→closedBall ξstar R,
        ∀p(hp:P≤p),∀κ:Icc k₀ k₁,
          let ξ:Fin N→E:=Ξ p hp κ
          let U:=fun x=>((A p hp).d (κ,Ξ p hp κ)).sumU x+((A p hp).a (κ,Ξ p hp κ)).φ x
          let V:=fun x=>((A p hp).d (κ,Ξ p hp κ)).sumV x+((A p hp).a (κ,Ξ p hp κ)).ψ x
          (A p hp).F κ ξ=0 ∧
          ‖ξ-ξstar‖≤D/p ∧ ‖WithLp.toLp 2 ξ-WithLp.toLp 2 ξstar‖≤D/p ∧
          (∀i:Fin N,nonlinearForce p ((κ:ℝ)*p) U V (ξ i) (3*ρ)=0) ∧
          (∀j:Fin N×Fin 2,((A p hp).a (κ,Ξ p hp κ)).c j=0) ∧
          ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) ∧
          ‖ξ-ξstar-(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
            L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar)‖≤Cf/p^2 ∧
          ‖WithLp.toLp 2 ξ-WithLp.toLp 2 (ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
            L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar))‖≤Cf/p^2 ∧
          (N=1 → let ε:=Real.exp (-(p*concentrationRate κ))
            (‖ξ-ξstar‖≤Cs*(ε^(m-2)+p*ε^η) ∧
              ∀i:Fin N,‖ξ i-ξstar i‖≤Cs*(ε^(m-2)+p*ε^η)) ∧
            (‖ξ-ξstar‖≤Cs*p*ε^η ∧ ∀i:Fin N,‖ξ i-ξstar i‖≤Cs*p*ε^η)) := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,C,B,b,D,hR,hρ,hH,hCg,hP₀,hCc,hC,hB,hbpos,hD,
    hK,hconv,hint,hsub,hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A₀,Ξ₀,hdata⟩:=
    original_refined_actual_zero_family hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit
  let K:=closedBall ξstar R
  obtain ⟨PF,Cf₀,hPF,hCf₀,hfirst⟩:=actual_family_first_order_location
    (k₁:=k₁) (ρ:=ρ) (H:=H) (Cg:=Cg) (m:=m) (η:=η) (Ccorr:=Ccorr)
    (B:=B) (b:=b) (χ:=χ) hΩ hb hg hholder hα₀ hα₀1 hK hconv hsub (interior_subset hint) L hHess hcrit hk₀ hC hD
  obtain ⟨PS,Cs,hPS,hCs,hRobin,hsingle⟩:=same_actual_family_single_center_estimate
    (k₁:=k₁) (ρ:=ρ) (H:=H) (Cg:=Cg) (m:=m) (η:=η) (Ccorr:=Ccorr)
    (B:=B) (b:=b) (χ:=χ) (D:=D) hΩ hb hg hK hsub ha L hHess hcrit hk₀ hC
      (by linarith : η ≤ m-2)
  obtain ⟨Knorm,hKn,hNorm⟩:=configuration_euclidean_norm_bound N
  let Cf:=Knorm*Cf₀
  have hKn0:0≤Knorm:=by linarith
  have hCf:0<Cf:=mul_pos (lt_of_lt_of_le zero_lt_one hKn) hCf₀
  let P:=max P₀ (max PF PS)
  have hP₀P:P₀≤P:=le_max_left _ _
  have hPFP:PF≤P:=(le_max_left _ _).trans (le_max_right _ _)
  have hPSP:PS≤P:=(le_max_right _ _).trans (le_max_right _ _)
  let A:(p:ℝ)→P≤p→ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K:=
    fun p hp=>A₀ p (hP₀P.trans hp)
  let Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K:=fun p hp κ=>Ξ₀ p (hP₀P.trans hp) κ
  refine ⟨R,ρ,χ,H,Cg,P,Ccorr,C,B,b,D,Cf,Cs,hR,hρ,hH,hCg,hP₀.trans_le hP₀P,
    hCc,hC,hB,hbpos,hD,hCf,hCs,hK,hconv,hint,hsub,hχinf,hχb,hχone,hχcut,hχ01,hnear,
    hinside,hsep,hRobin,A,Ξ,?_⟩
  intro p hp κ
  have hh:=hdata p (hP₀P.trans hp) κ
  have hf:=hfirst p (hPFP.trans hp) (A p hp) κ (Ξ p hp κ) hh.1 hh.2.1
  have hn:‖((Ξ p hp κ:K):Fin N→E)-ξstar-(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
      L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar)‖≤Cf/p^2:=by
    exact hf.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hCf₀.le hKn) (sq_nonneg p))
  have he:‖WithLp.toLp 2 ((Ξ p hp κ:K):Fin N→E)-WithLp.toLp 2
      (ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
        L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar))‖≤Cf/p^2:=by
    have hx:=hNorm ((Ξ p hp κ:K):Fin N→E)
      (ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) • L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar))
    rw [sub_add_eq_sub_sub] at hx
    exact (hx.trans (mul_le_mul_of_nonneg_left hf hKn0)).trans_eq (by dsimp [Cf]; ring)
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,
    hh.2.2.2.2.2.1,hh.2.2.2.2.2.2,hn,he,
    hsingle p (hPSP.trans hp) (A p hp) κ (Ξ p hp κ) hh.1 hh.2.1⟩

/-- Complete original center first-correction corollary. The construction,
actual normalized force, selected zero, original multipliers, and both
asymptotic conclusions all concern one and the same family. Constants
and the threshold precede both p and kappa. -/
theorem actual_original_center_first_correction {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧ 0<η ∧ η<1 ∧ η < m-2 ∧
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P Ccorr C B b D Cf Cs:ℝ,
      0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧ 0<B ∧ 0<b ∧ 0<D ∧ 0<Cf ∧ 0<Cs ∧
      IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
      ξstar∈interior (closedBall ξstar R) ∧ closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      ContDiff ℝ ∞ χ ∧ (∀s,|χ s|≤1) ∧
      (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      (N=1 → ∀i:Fin N,DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξstar i)=0) ∧
      ∃A:(p:ℝ)→P≤p→ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ
          (closedBall ξstar R),
      ∃Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→closedBall ξstar R,
        ∀p(hp:P≤p),∀κ:Icc k₀ k₁,
          let ξ:Fin N→E:=Ξ p hp κ
          let U:=fun x=>((A p hp).d (κ,Ξ p hp κ)).sumU x+((A p hp).a (κ,Ξ p hp κ)).φ x
          let V:=fun x=>((A p hp).d (κ,Ξ p hp κ)).sumV x+((A p hp).a (κ,Ξ p hp κ)).ψ x
          (A p hp).F κ ξ=0 ∧
          ‖ξ-ξstar‖≤D/p ∧ ‖WithLp.toLp 2 ξ-WithLp.toLp 2 ξstar‖≤D/p ∧
          (∀i:Fin N,nonlinearForce p ((κ:ℝ)*p) U V (ξ i) (3*ρ)=0) ∧
          (∀j:Fin N×Fin 2,((A p hp).a (κ,Ξ p hp κ)).c j=0) ∧
          ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) ∧
          ‖ξ-ξstar-(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
            L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar)‖≤Cf/p^2 ∧
          ‖WithLp.toLp 2 ξ-WithLp.toLp 2 (ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
            L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar))‖≤Cf/p^2 ∧
          (N=1 → let ε:=Real.exp (-(p*concentrationRate κ))
            (‖ξ-ξstar‖≤Cs*(ε^(m-2)+p*ε^η) ∧
              ∀i:Fin N,‖ξ i-ξstar i‖≤Cs*(ε^(m-2)+p*ε^η)) ∧
            (‖ξ-ξstar‖≤Cs*p*ε^η ∧ ∀i:Fin N,‖ξ i-ξstar i‖≤Cs*p*ε^η)) := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩:=construction_parameter_selection hk₀ hk
  refine ⟨m,η,hm0,hη,hη1,by linarith,?_⟩
  exact actual_original_center_first_correction_with_parameters hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm
    hσ hσ2 hη hη1 hηm ha L hHess hcrit

end PlanarArxiv.Construction
