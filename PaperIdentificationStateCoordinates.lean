import PaperIdentificationActualMatchingState

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.Matching RadialShooting RadialPower.ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem matching_state_coordinate_errors {N:ℕ} {p κ C:ℝ} (hp:0<p)
    (R:Plane→ℝ) (G:Plane→Plane→ℝ) (ξ:Fin N→Plane) (L s:Fin N→ℝ)
    (h:‖(fun i=>(L i-p*concentrationRate κ,p*(s i-massRatioParameter RadialShooting.globalSolution κ)))-
      leadingConfiguration κ R G ξ‖≤C/p) :
    ∀i,|L i-p*concentrationRate κ-radialLambda κ-2*Real.pi*configurationPhi R G ξ i|≤C/p ∧
      |s i-massRatioParameter RadialShooting.globalSolution κ-radialT κ/p|≤C/p^2 := by
  intro i
  let z:Fin N→ℝ×ℝ:=fun i=>(L i-p*concentrationRate κ,p*(s i-massRatioParameter RadialShooting.globalSolution κ))
  have hh:=norm_le_pi_norm (z-leadingConfiguration κ R G ξ) i
  have hfirst:=((norm_fst_le ((z-leadingConfiguration κ R G ξ) i)).trans hh).trans h
  have hsecond:=((norm_snd_le ((z-leadingConfiguration κ R G ξ) i)).trans hh).trans h
  change |L i-p*concentrationRate κ-(2*Real.pi*configurationPhi R G ξ i+radialLambda κ)|≤C/p at hfirst
  change |p*(s i-massRatioParameter RadialShooting.globalSolution κ)-radialT κ|≤C/p at hsecond
  constructor
  · convert hfirst using 1
    congr 1
    ring
  · have he:s i-massRatioParameter RadialShooting.globalSolution κ-radialT κ/p=
        (p*(s i-massRatioParameter RadialShooting.globalSolution κ)-radialT κ)/p:=by field_simp
    rw [he,abs_div,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right hsecond hp.le).trans_eq (by ring)

/-- The universal radial terms cancel between any actual multi-core
state and a ground-state core at exactly the same exponents. -/
theorem matched_core_ground_comparison {p lam t s₀ L G s sg Φ R C D:ℝ}
    (hL:|L-p*lam-t-2*Real.pi*Φ|≤C/p)
    (hG:|G-p*lam-t-2*Real.pi*R|≤D/p)
    (hs:|s-s₀|≤C/p^2) (hsg:|sg-s₀|≤D/p^2) :
    |L-G-2*Real.pi*(Φ-R)|≤(C+D)/p ∧ |s-sg|≤(C+D)/p^2 := by
  constructor
  · have he:L-G-2*Real.pi*(Φ-R)=(L-p*lam-t-2*Real.pi*Φ)-(G-p*lam-t-2*Real.pi*R):=by ring
    rw [he]
    exact ((abs_sub _ _).trans (add_le_add hL hG)).trans_eq (by ring)
  · have he:s-sg=(s-s₀)-(sg-s₀):=by ring
    rw [he]
    exact ((abs_sub _ _).trans (add_le_add hs hsg)).trans_eq (by ring)

end PlanarArxiv.Multicore
