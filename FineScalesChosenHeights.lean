import FineScalesActualHeights
import UniqueReducedZeroOriginalFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff
namespace RadialPower.FineScales
open ReducedEquations NonlinearFixedPoint LinearInverse ProjectionCell Matching Geometric
  MatchingGreen TransportCorrection ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original normalized height expansions for the same selected family.
The actual matching equation and its tube membership are supplied internally.
The point hypotheses are the location and center comparison of the genuine peaks. -/
theorem actual_chosen_peak_heights_fine_expansion {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg)
    {K:Set (Fin N → Plane)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ → ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0)
    (hCcorr:0 < Ccorr) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p Cf:ℝ,P ≤ p→
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cf p χ K,
      ∀t:Icc k₀ k₁×K,∀i:Fin N,
        let d:=A.d t
        let δ:=Real.exp (-(p*concentrationRate t.1+(d.z i).1))
        let ellstar:=2*Real.pi*configurationPhi (canonicalRobin hΩ hb hg)
          (fun x y=>canonicalGreen hΩ hb hg (x,y)) t.2 i+radialLambda t.1
        let s₀:=massRatioParameter globalSolution t.1
        let U:=fun x:Plane=>d.sumU x+(A.a t).φ x
        let V:=fun x:Plane=>d.sumV x+(A.a t).ψ x
        ∀xU xV:Plane,‖xU-t.2.1 i‖ ≤ δ→‖xV-t.2.1 i‖ ≤ δ→
        U (t.2.1 i) ≤ U xU→V (t.2.1 i) ≤ V xV→
        |U xU/Real.exp (1/(1+(t.1:ℝ)))-
          (1+(-Real.log p+2*concentrationRate t.1+2*ellstar+s₀)/((t.1:ℝ)*p))|+
        |V xV/Real.exp ((t.1:ℝ)/(1+(t.1:ℝ)))-
          (1+(-Real.log p-Real.log t.1+2*concentrationRate t.1/(t.1:ℝ)+2*ellstar)/p)|
          ≤ C*(Real.log p)^2/p^2 := by
  obtain ⟨P,C,hP,hC,h⟩:=actual_peak_heights_fine_expansion hΩ hb hg
    hJ hk₀ hk hm hρ hH hCg hCg hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hone hcut hCcorr
  refine ⟨P,C,hP,hC,?_⟩
  intro p Cf hp A t i d δ ellstar s₀ U V xU xV hxU hxV hcU hcV
  have hp':P ≤ d.p:=by simpa only [d,A.hdp] using hp
  have htube:‖d.z-leadingConfiguration d.κ (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ‖ ≤ 1:=by
    simpa only [d,A.hdk,A.hdx] using (A.htube t).le
  have hh:=h d hp' htube (A.a t) i xU xV
  simp only [d,A.hdp,A.hdk,A.hdx] at hh
  exact hh hxU hxV hcU hcV

end RadialPower.FineScales
