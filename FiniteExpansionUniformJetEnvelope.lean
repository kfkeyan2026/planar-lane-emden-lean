import FiniteExpansionJetMajorant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- One integrable envelope controls every actual source jet up to N and
all bounded logarithmic profile perturbations; the extra W^j allows the
multilinear factors arising from differentiation in the Banach variable. -/
theorem parameterPower_uniform_log_jet_envelope (N : ℕ) (C₀ : ℝ)
    {w : ℝ → ℝ} {K e : ℝ} (hK : 0 ≤ K) (he : 0 < e)
    (hw : ∀ r > 0, |w r| ≤ K*radialLogWeight r)
    (hmom : ∀ n : ℕ, IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r^n*
      Real.exp (w r+e*radialLogWeight r)) (Ioi 0)) :
    ∃ ρ₀ η : ℝ, 0 < ρ₀ ∧ 0 < η ∧ ∀ j : ℕ, ∃ G : ℝ → ℝ,
      IntegrableOn (fun r => radialSourceWeight r*G r) (Ioi 0) ∧
      (∀ r > 0, 0 ≤ G r) ∧
      ∀ v : ℝ → ℝ, (∀ r > 0, |v r| ≤ η) →
        (∀ r > 0, w r+radialLogWeight r*v r ≤ C₀) →
        ∀ n ≤ N, ∀ ρ ∈ Icc 0 ρ₀, ∀ r > 0,
          ‖iteratedFDerivWithin ℝ n (fun p : ℝ×ℝ => parameterPower p.1 p.2)
            {p | 0 ≤ p.1} (ρ,w r+radialLogWeight r*v r)‖*radialLogWeight r^j ≤ G r := by
  obtain ⟨ζ,η,hζ,hζ1,hη,hslack⟩ := exists_jet_perturbation_slack hK he
  obtain ⟨ρ₀,A,hρ₀,hA,hN,hjet⟩ := parameterPower_full_uniform_bound N C₀ ζ hζ hζ1
  let M := parameterPowerPolynomialOrder N
  refine ⟨ρ₀,η,hρ₀,hη,?_⟩
  intro j
  let G := fun r => A*(1+(K+η)^M)*radialLogWeight r^(M+j)*Real.exp (w r+e*radialLogWeight r)
  refine ⟨G,?_,?_,?_⟩
  · have hi : IntegrableOn (fun r => (A*(1+(K+η)^M))*
        (radialSourceWeight r*radialLogWeight r^(M+j)*Real.exp (w r+e*radialLogWeight r)))
        (Ioi 0) := (hmom (M+j)).const_mul (A*(1+(K+η)^M))
    apply hi.congr_fun _ measurableSet_Ioi
    intro r hr; dsimp [G]; ring
  · intro r hr
    have hW := (radialLogWeight_pos hr.le).le
    dsimp [G]; positivity
  · intro v hv hupper n hn ρ hρ r hr
    have h1 := hjet n hn ρ (w r+radialLogWeight r*v r) hρ.1 hρ.2 (hupper r hr)
    have h2 := perturbed_power_polynomial_majorant M j (radialLogWeight_ge_one hr.le)
      hK hη.le hζ.le hζ1.le (hw r hr) (hv r hr) hslack
    calc
      _ ≤ (A*(1+|w r+radialLogWeight r*v r|^M)*
          Real.exp ((1-ζ)*(w r+radialLogWeight r*v r)))*radialLogWeight r^j :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (radialLogWeight_pos hr.le).le j)
      _ = A*((1+|w r+radialLogWeight r*v r|^M)*
          Real.exp ((1-ζ)*(w r+radialLogWeight r*v r))*radialLogWeight r^j) := by ring
      _ ≤ A*((1+(K+η)^M)*radialLogWeight r^(M+j)*Real.exp (w r+e*radialLogWeight r)) :=
        mul_le_mul_of_nonneg_left h2 hA.le
      _ = G r := by dsimp [G]; ring

end RadialPower

#print axioms RadialPower.parameterPower_uniform_log_jet_envelope
