import FiniteExpansionSquaredUniform
import FiniteExpansionJetMajorant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- Integrable envelopes for the actual ordinary two-dimensional jets of
the squared source, including the two-sided parameter boundary t=0. -/
theorem squaredParameterSource_uniform_weighted_jet_envelope (N : ℕ) (C₀ : ℝ)
    {w W : ℝ → ℝ} {K e : ℝ} (hK : 0 ≤ K) (he : 0 < e)
    (hW : ∀ r > 0, 1 ≤ W r)
    (hw : ∀ r > 0, |w r| ≤ K*W r)
    (hmom : ∀ n : ℕ, IntegrableOn (fun r => radialSourceWeight r*W r^n*
      Real.exp (w r+e*W r)) (Ioi 0)) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ δ ≤ 1 ∧ (N:ℝ)*δ^2 < 1 ∧
      ∀ j : ℕ, ∃ G : ℝ → ℝ,
      IntegrableOn (fun r => radialSourceWeight r*G r) (Ioi 0) ∧
      (∀ r > 0, 0 ≤ G r) ∧
      ∀ v : ℝ → ℝ, (∀ r > 0, |v r| ≤ η) →
        (∀ r > 0, w r+W r*v r ≤ C₀) →
        ∀ n ≤ N, ∀ t : ℝ, |t| ≤ δ → ∀ r > 0,
          ‖iteratedFDeriv ℝ n squaredParameterSource (t,w r+W r*v r)‖*W r^j ≤ G r := by
  obtain ⟨ζ,η,hζ,hζ1,hη,hslack⟩ := exists_jet_perturbation_slack hK he
  obtain ⟨δ,A,hδ,hA,hδ1,hN,hjet⟩ := squaredParameterSource_uniform_jet_bound N C₀ ζ hζ hζ1
  let M := parameterPowerPolynomialOrder N
  refine ⟨δ,η,hδ,hη,hδ1,hN,?_⟩
  intro j
  let G := fun r => A*(1+(K+η)^M)*W r^(M+j)*Real.exp (w r+e*W r)
  refine ⟨G,?_,?_,?_⟩
  · have hi : IntegrableOn (fun r => (A*(1+(K+η)^M))*
        (radialSourceWeight r*W r^(M+j)*Real.exp (w r+e*W r)))
        (Ioi 0) := (hmom (M+j)).const_mul (A*(1+(K+η)^M))
    apply hi.congr_fun _ measurableSet_Ioi
    intro r hr
    dsimp [G]
    ring
  · intro r hr
    have hW0 : 0 ≤ W r := zero_le_one.trans (hW r hr)
    dsimp [G]
    positivity
  · intro v hv hupper n hn t ht r hr
    have h1 := hjet n hn t (w r+W r*v r) ht (hupper r hr)
    have h2 := perturbed_power_polynomial_majorant M j (hW r hr)
      hK hη.le hζ.le hζ1.le (hw r hr) (hv r hr) hslack
    calc
      _ ≤ (A*(1+|w r+W r*v r|^M)*
          Real.exp ((1-ζ)*(w r+W r*v r)))*W r^j :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (zero_le_one.trans (hW r hr)) j)
      _ = A*((1+|w r+W r*v r|^M)*
          Real.exp ((1-ζ)*(w r+W r*v r))*W r^j) := by ring
      _ ≤ A*((1+(K+η)^M)*W r^(M+j)*Real.exp (w r+e*W r)) :=
        mul_le_mul_of_nonneg_left h2 hA.le
      _ = G r := by dsimp [G]; ring

end RadialPower

#print axioms RadialPower.squaredParameterSource_uniform_weighted_jet_envelope
