import MainPropertiesLocationRates
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperFirstCorrectionActualFirstEndpoint
import PaperFirstCorrectionSameSingleFamily
import ConstructionParameterSelection
import NonlinearExponentialSmallness
import ReducedCenterConfigurationNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionCell ReducedEquations ReducedC1
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem main_properties_uniform_exponential_rate {k₀ k₁ η:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hη:0<η) :
    ∃c:ℝ,0<c ∧ ∀p κ:ℝ,0≤p→κ∈Icc k₀ k₁→
      (Real.exp (-(p*concentrationRate κ)))^η≤Real.exp (-c*p) := by
  let c:=η*(k₀/(2*(1+k₁)))
  have hk₁:0<k₁:=hk₀.trans_le hk
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro p κ hp hκ
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonneg_left (concentrationRate_compact_bounds hk₀ hκ).2.1
    (mul_nonneg hη.le hp)
  dsimp [c]
  nlinarith

/-- The actual exponential scale absorbs the factor p in the physical
peak displacement, uniformly over the original compact ratio interval. -/
theorem main_properties_peak_polynomial_rate {k₀ k₁ η:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hη:0<η) :
    ∃P:ℝ,0<P ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→
      p*(Real.exp (-(p*concentrationRate κ)))^η≤1/p^2 := by
  obtain ⟨c,hc,hRate⟩:=main_properties_uniform_exponential_rate hk₀ hk hη
  have ht:Tendsto (fun p:ℝ=>p^3*Real.exp (-c*p)) atTop (𝓝 0):=by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) c hc
  obtain ⟨P,hP⟩:=eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 1 P,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro p κ hp hκ
  have hp1:1≤p:=(le_max_left _ _).trans hp
  have hp0:0<p:=zero_lt_one.trans_le hp1
  have hb: p^3*(Real.exp (-(p*concentrationRate κ)))^η≤1:=
    (mul_le_mul_of_nonneg_left (hRate p κ hp0.le hκ) (by positivity)).trans
      (hP p ((le_max_right _ _).trans hp)).le
  apply (le_div_iff₀ (sq_pos_of_pos hp0)).mpr
  nlinarith

/-- Refined location and the literal Ce^(-cp)p one-bubble bound hold
for every located zero of the same actual refined family. -/
theorem main_properties_same_zero_location {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hconv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations N Ω)
    {ξstar:Fin N→E} (hstar:ξstar∈K)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0)
    {k₀ k₁ ρ H Cg m η Ccorr C B b D:ℝ} {χ:ℝ→ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hC:0<C) (hD:0<D) (hη:0<η) (hηm:η ≤ m-2) :
    ∃P Cf Cs c:ℝ,1<P ∧ 0<Cf ∧ 0<Cs ∧ 0<c ∧
      ∀p≥P,∀A:ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,A.F κ ξ=0 → ‖ξ.val-ξstar‖≤D/p →
        ‖ξ.val-ξstar-(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
          L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar)‖≤Cf/p^2 ∧
        ‖WithLp.toLp 2 ξ.val-WithLp.toLp 2
          (ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
            L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar))‖≤Cf/p^2 ∧
        (N=1 → ‖ξ.val-ξstar‖≤Cs*p*Real.exp (-c*p) ∧
          ∀i:Fin N,‖ξ.val i-ξstar i‖≤Cs*p*Real.exp (-c*p)) := by
  obtain ⟨PF,Cf₀,hPF,hCf₀,hFirst⟩:=actual_family_first_order_location
    (k₁:=k₁) (ρ:=ρ) (H:=H) (Cg:=Cg) (m:=m) (η:=η) (Ccorr:=Ccorr)
    (B:=B) (b:=b) (χ:=χ) hΩ hb hg hholder hα₀ hα₀1 hK hconv hsub hstar L hHess hcrit hk₀ hC hD
  obtain ⟨PS,Cs,hPS,hCs,_hRobin,hSingle⟩:=same_actual_family_single_center_estimate
    (k₁:=k₁) (ρ:=ρ) (H:=H) (Cg:=Cg) (m:=m) (η:=η) (Ccorr:=Ccorr)
    (B:=B) (b:=b) (χ:=χ) (D:=D) hΩ hb hg hK hsub (hsub hstar) L hHess hcrit hk₀ hC hηm
  obtain ⟨c,hc,hRate⟩:=main_properties_uniform_exponential_rate hk₀ hk hη
  obtain ⟨Knorm,hKn,hNorm⟩:=configuration_euclidean_norm_bound N
  have hKn0:0≤Knorm:=zero_le_one.trans hKn
  refine ⟨max PF PS,Knorm*Cf₀,Cs,c,hPF.trans_le (le_max_left _ _),
    mul_pos (zero_lt_one.trans_le hKn) hCf₀,hCs,hc,?_⟩
  intro p hp A κ ξ hz hd
  have hpF:PF≤p:=(le_max_left _ _).trans hp
  have hpS:PS≤p:=(le_max_right _ _).trans hp
  have hp0:0<p:=zero_lt_one.trans (hPF.trans_le hpF)
  have hf:=hFirst p hpF A κ ξ hz hd
  refine ⟨hf.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hCf₀.le hKn) (sq_nonneg p)),?_,?_⟩
  · have hh:=hNorm ξ.val (ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
      L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar))
    rw [sub_add_eq_sub_sub] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left hf hKn0)).trans_eq (by ring)
  · intro hN
    have hs:=(hSingle p hpS A κ ξ hz hd hN).2
    have he:=mul_le_mul_of_nonneg_left (hRate p κ hp0.le κ.property) (mul_nonneg hCs.le hp0.le)
    exact ⟨hs.1.trans he,fun i=>(hs.2 i).trans he⟩

end PlanarArxiv.Construction
