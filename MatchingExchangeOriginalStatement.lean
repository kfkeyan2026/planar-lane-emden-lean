import MatchingExchangeLimits
import MatchingExchangeCoefficientIdentification
import MatchingExchangeProjection
import MatchingExchangeEndpointTransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology
namespace RadialPower.MatchingExchange
open Matching ProjectionCell ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Original exact coefficient identities, with actual shooting data and
actual first-order matching coefficients throughout. -/
theorem original_matching_coefficient_exchange {κ : ℝ} (hκ : 0<κ) :
    massRatioParameter globalSolution (1/κ)= -massRatioParameter globalSolution κ ∧
    radialLambda (1/κ)=radialLambda κ+massRatioParameter globalSolution κ/2 ∧
    radialT (1/κ)= -κ*radialT κ+(κ-1)*massRatioParameter globalSolution κ+
      (κ+1)*(massRatioParameter globalSolution κ)^2/2 := by
  exact ⟨actual_shape_reciprocal globalSolution hκ,
    matching_coefficients_identified_by_exchange hκ
      (exchange_parameter_limits hκ (massRatioParameter globalSolution κ) (radialT κ))⟩

/-- The genuine finite-exponent radial solution exchanges exactly, together
with both canonical physical profiles and all four source-integral tails. -/
theorem original_finite_profile_exchange {p q s : ℝ}
    (hp : 1<p) (hq : 1<q) (hs : -q<s) (a : PowerSolution p q s) :
    let C:=1+s/q
    let D:=C^((q+1)/(p+1))
    let τ:=C^(-(p*q-1)/(2*(p+1)))
    0<C ∧ 0<D ∧ 0<τ ∧ τ^2*C^q/D=1 ∧ τ^2*D^p/C=1 ∧
    -p<p*(D⁻¹-1) ∧ ∃b:PowerSolution q p (p*(D⁻¹-1)),
      (∀r:ℝ,b.u r=(a.v (τ*r)+p)/D-p ∧ b.v r=(a.u (τ*r)+q)/C-q) ∧
      (∀L:ℝ,amplitudeU q p (L-Real.log τ)=amplitudeV p q L*D ∧
        amplitudeV q p (L-Real.log τ)=amplitudeU p q L*C) ∧
      (∀L:ℝ,∀ξ:E,canonicalPhysicalU b (L-Real.log τ) ξ=canonicalPhysicalV a L ξ ∧
        canonicalPhysicalV b (L-Real.log τ) ξ=canonicalPhysicalU a L ξ) ∧
      massA b=massB a/D ∧ massB b=massA a/C ∧
      tailC b=(tailD a+p-massB a*Real.log τ)/D-p ∧
      tailD b=(tailC a+q-massA a*Real.log τ)/C-q := by
  dsimp only
  obtain ⟨hC,hD,hτ,hU,hV,hshape⟩ := exchange_factors hp hq hs
  obtain ⟨b,hb⟩ := exchanged_power_solution hp hq hs a
  exact ⟨hC,hD,hτ,hU,hV,hshape,b,(fun r => ⟨hb.1 r,hb.2 r⟩),
    actual_amplitudes_exchange hp hq hs,
    fun L ξ=>canonical_physical_cells_exchange hp hq hs a L ξ b,
    exchanged_power_tail_data hp hq hs a b⟩

/-- Both original matching equations vanish exactly when their exchanged
canonical equations vanish. -/
theorem original_matching_equations_exchange {n : ℕ} {p κ : ℝ}
    (hp : 1<p) (hκ : 0<κ) (hq : 1<κ*p)
    (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E) (z : Fin n→ℝ×ℝ)
    (hs : ∀i,-(κ*p) < massRatioParameter globalSolution κ+(z i).2/p) :
    matchingSystem (κ*p) (1/κ) R G ξ (exchangedMatchingState p κ z)=0 ↔
      matchingSystem p κ R G ξ z=0 := by
  rw [canonical_matching_system_exchange hp hκ hq R G ξ z hs]
  constructor
  · intro he
    funext i
    have hi:=congrFun he i
    have hf:=congrArg Prod.fst hi
    have hg:=congrArg Prod.snd hi
    have hc:0<1+(massRatioParameter globalSolution κ+(z i).2/p)/(κ*p) :=
      (exchange_factors hp hq (hs i)).1
    have hd:0<(1+(massRatioParameter globalSolution κ+(z i).2/p)/(κ*p))^((κ*p+1)/(p+1)) :=
      (exchange_factors hp hq (hs i)).2.1
    apply Prod.ext
    · exact (div_eq_zero_iff.mp hg).resolve_right hc.ne'
    · exact (div_eq_zero_iff.mp hf).resolve_right hd.ne'
  · intro he
    simp only [he,Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,zero_div]
    rfl

/-- The same actual H01 projections supply the exchanged profiles, on the
same bounded open domain. The upstream result also proves AE uniqueness. -/
theorem original_dirichlet_projection_exchange {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q s : ℝ} (hp : 1<p) (hq : 1<q) (hs : -q<s)
    (a : PowerSolution p q s) (L : ℝ) (ξ : E) :
    let C:=1+s/q
    let D:=C^((q+1)/(p+1))
    let τ:=C^(-(p*q-1)/(2*(p+1)))
    ∀b:PowerSolution q p (p*(D⁻¹-1)),∃PU PV:E→ℝ,
      IsH01Poisson Ω (fun x=>(max (canonicalPhysicalV a L ξ x) 0)^p) PU ∧
      IsH01Poisson Ω (fun x=>(max (canonicalPhysicalU a L ξ x) 0)^q) PV ∧
      IsH01Poisson Ω (fun x=>(max (canonicalPhysicalV b (L-Real.log τ) ξ x) 0)^q) PV ∧
      IsH01Poisson Ω (fun x=>(max (canonicalPhysicalU b (L-Real.log τ) ξ x) 0)^p) PU := by
  dsimp only
  intro b
  obtain ⟨PU,PV,hU,hV,hU',hV',_⟩ := actual_dirichlet_projections_exchange hΩ hb hp hq hs a L ξ b
  exact ⟨PU,PV,hU,hV,hU',hV'⟩

/-- Original conditional endpoint consequence, expressed as an eventual
bounded remainder for Lambda and the exact relative asymptotic for T. -/
theorem original_endpoint_coefficient_exchange {c B C : ℝ}
    (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hs : ∀ᶠκ:ℝ in atTop,|massRatioParameter globalSolution κ|≤B)
    (hL : ∀ᶠκ:ℝ in atTop,|radialLambda κ-κ/2|≤C)
    (hT : Tendsto (fun κ:ℝ=>radialT κ/κ) atTop (𝓝 (-2/c))) :
    (∀ᶠκ:ℝ in 𝓝[>] (0:ℝ),|radialLambda κ-1/(2*κ)|≤C+B/2) ∧
    Tendsto (fun κ:ℝ=>(c*κ^2/2)*radialT κ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  exact reciprocal_endpoint_coefficients radialLambda radialT (massRatioParameter globalSolution)
    hc hB hC (fun _ hk=>(original_matching_coefficient_exchange hk).2.1)
    (fun _ hk=>(original_matching_coefficient_exchange hk).2.2) hs hL hT

end RadialPower.MatchingExchange
