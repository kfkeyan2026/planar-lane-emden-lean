import MatchingComplete
import LinearActualLinearBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.FineScales
open Matching MatchingGreen LinearInverse ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The exact leading scale in the manuscript's p,q normalization. -/
theorem leading_scale_pq_identity {p κ:ℝ} (hp:0 < p) (hκ:0 < κ) :
    p*concentrationRate κ=p*(κ*p)/(2*(p+κ*p)) := by
  have h1:1+κ≠0:=ne_of_gt (by positivity)
  have h2:p+κ*p≠0:=ne_of_gt (by positivity)
  unfold concentrationRate
  field_simp

/-- Every actual root in the original matching tube has the two fine
remainders. The root is identified by genuine matching uniqueness, rather
than imposing the asymptotic bounds on a selected parameter. -/
theorem uniform_actual_matching_scale_shape {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁:ℝ} (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) :
    let R:=canonicalRobin hΩ hb hg
    let G:=fun x y=>canonicalGreen hΩ hb hg (x,y)
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p κ:ℝ,P ≤ p→κ∈Icc k₀ k₁→
      ∀ξ∈K,∀z:Fin N→ℝ×ℝ,
      ‖z-leadingConfiguration κ R G ξ‖ ≤ 1→matchingSystem p κ R G ξ z=0→
      ∀i:Fin N,
        |(z i).1-(2*Real.pi*configurationPhi R G ξ i+radialLambda κ)| ≤ C/p ∧
        |Real.log (1/Real.exp (-(p*concentrationRate κ+(z i).1)))-
          (p*(κ*p)/(2*(p+κ*p))+2*Real.pi*configurationPhi R G ξ i+radialLambda κ)| ≤ C/p ∧
        |(massRatioParameter globalSolution κ+(z i).2/p)-
          (massRatioParameter globalSolution κ+radialT κ/p)| ≤ C/p^2 := by
  dsimp only
  obtain ⟨U,P,C,_hU,hKU,_hUa,hP,hC,hroot⟩:=actual_full_matching
    hΩ hb hg hk₀ hk hK hsub
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hp hκ ξ hξ z htube hmatch i
  obtain ⟨hp1,_hq,Z,_hZ,hz⟩:=hroot p κ hp hκ
  obtain ⟨_hC1,herr,_htube,_hmatch,_hDF,hunique⟩:=hz ξ (hKU hξ)
  have he:z=Z ξ:=hunique z htube hmatch
  have hnorm:‖z-leadingConfiguration κ (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) ξ‖ ≤ C/p:=by rw [he]; exact herr
  have hf:|(z i).1-(2*Real.pi*configurationPhi (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) ξ i+radialLambda κ)| ≤ C/p:=by
    have hh:=(norm_fst_le ((z-leadingConfiguration κ (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) ξ) i)).trans
      ((norm_le_pi_norm _ i).trans hnorm)
    exact hh
  have hs:|(z i).2-radialT κ| ≤ C/p:=by
    have hh:=(norm_snd_le ((z-leadingConfiguration κ (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) ξ) i)).trans
      ((norm_le_pi_norm _ i).trans hnorm)
    exact hh
  have hp0:0 < p:=zero_lt_one.trans hp1
  refine ⟨hf,?_,?_⟩
  · rw [one_div,Real.log_inv,Real.log_exp,neg_neg,← leading_scale_pq_identity hp0 (hk₀.trans_le hκ.1)]
    convert hf using 1
    congr 1
    ring
  · have heq:(massRatioParameter globalSolution κ+(z i).2/p)-
        (massRatioParameter globalSolution κ+radialT κ/p)=((z i).2-radialT κ)/p:=by ring
    rw [heq,abs_div,abs_of_pos hp0]
    calc
      |(z i).2-radialT κ|/p ≤ (C/p)/p:=div_le_div_of_nonneg_right hs hp0.le
      _=C/p^2:=by ring

/-- The fine scale and shape formulas for the exact background record.
The tube condition is genuine matching data, not an error estimate. -/
theorem actual_background_scale_shape {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁:ℝ} (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀ρ H Cg Cr m:ℝ,
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ‖d.z-leadingConfiguration d.κ (canonicalRobin hΩ hb hg)
        (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ‖ ≤ 1→∀i,
      |(d.z i).1-(2*Real.pi*configurationPhi (canonicalRobin hΩ hb hg)
        (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ i+radialLambda d.κ)| ≤ C/d.p ∧
      |Real.log (1/Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))-
        (d.p*(d.κ*d.p)/(2*(d.p+d.κ*d.p))+2*Real.pi*configurationPhi
          (canonicalRobin hΩ hb hg) (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ i+
          radialLambda d.κ)| ≤ C/d.p ∧
      |(matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).u 0-
        (massRatioParameter globalSolution d.κ+radialT d.κ/d.p)| ≤ C/d.p^2 := by
  obtain ⟨P,C,hP,hC,h⟩:=uniform_actual_matching_scale_shape hΩ hb hg hk₀ hk hK hsub
  refine ⟨P,C,hP,hC,?_⟩
  intro ρ H Cg Cr m d hp htube i
  have hh:=h d.p d.κ hp d.hκ d.ξ d.hξ d.z htube d.hmatch i
  simpa only [(matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).initial_u] using hh

/-- The constants used above are the actual entire radial constants and
satisfy the nonsingular two-by-two matching system. -/
theorem fine_constants_system {κ:ℝ} (hκ:0 < κ) :
    0 < radialDet κ ∧
    radialA κ*radialLambda κ+(radialAP κ/radialB κ)*radialT κ=radialJu κ ∧
    radialB κ*radialLambda κ+(radialBP κ/radialB κ)*radialT κ=radialJv κ :=
  ⟨(radial_coefficients_signs hκ).2.2.2.2,actual_leading_constants_solve hκ⟩

end RadialPower.FineScales
