import FineScalesMatchingRemainders
import UniqueReducedZeroOriginalFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.FineScales
open Matching MatchingGreen LinearInverse ProjectionCell Geometric TransportCorrection
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Uniform fine scales and actual profile shapes for every member of the
same previously constructed family. The family supplies its own exact
matching equation and tube membership; no asymptotic remainder is assumed. -/
theorem actual_chosen_matching_scale_shape {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁:ℝ} (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀ρ H Cg m η Ccorr Cf p:ℝ,∀χ:ℝ→ℝ,P ≤ p→
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cf p χ K,
      ∀t:Icc k₀ k₁×K,∀i:Fin N,
        let d:=A.d t
        let δ:=Real.exp (-(p*concentrationRate t.1+(d.z i).1))
        let ellstar:=2*Real.pi*configurationPhi (canonicalRobin hΩ hb hg)
          (fun x y=>canonicalGreen hΩ hb hg (x,y)) t.2 i+radialLambda t.1
        |(d.z i).1-ellstar| ≤ C/p ∧
        |Real.log (1/δ)-(p*((t.1:ℝ)*p)/(2*(p+(t.1:ℝ)*p))+ellstar)| ≤ C/p ∧
        |(matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).u 0-
          (massRatioParameter globalSolution t.1+radialT t.1/p)| ≤ C/p^2 := by
  obtain ⟨P,C,hP,hC,h⟩:=actual_background_scale_shape hΩ hb hg hk₀ hk hK hsub
  refine ⟨P,C,hP,hC,?_⟩
  intro ρ H Cg m η Ccorr Cf p χ hp A t i d δ ellstar
  have hp':P ≤ d.p:=by simpa only [d,A.hdp] using hp
  have htube:‖d.z-leadingConfiguration d.κ (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ‖ ≤ 1:=by
    simpa only [d,A.hdk,A.hdx] using (A.htube t).le
  have hh:=h ρ H Cg Cg m d hp' htube i
  have he: d.p*(d.κ*d.p)/(2*(d.p+d.κ*d.p))+2*Real.pi*configurationPhi
      (canonicalRobin hΩ hb hg) (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ i+
      radialLambda d.κ = p*((t.1:ℝ)*p)/(2*(p+(t.1:ℝ)*p))+ellstar:=by
    dsimp only [d,ellstar]
    rw [A.hdp,A.hdk,A.hdx]
    ring
  rw [he] at hh
  simpa only [d,A.hdp,A.hdk,A.hdx,δ,ellstar] using hh

end RadialPower.FineScales
