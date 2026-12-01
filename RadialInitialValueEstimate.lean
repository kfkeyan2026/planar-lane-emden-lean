import RadialMatrixEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

/-- Lemma 2.5: one constant works for every matrix with the same local and
power-tail bounds. The norm is exactly the sum of component logarithmic norms.
The a.e. equation permits discontinuous coefficients and forcing; no two-sided
derivative at the centre is required. Weighted forcing integrability already
gives the stated far-field conclusion, without the extra polynomial bound. -/
theorem radial_initial_value_estimate {n : ℕ} (hn : 0 < n) {M C m : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hm : 2 < m) :
    ∃ C_B : ℝ, 0 < C_B ∧
    ∀ (B : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (z dz h : ℝ → (Fin n → ℝ)),
    (∀ t ∈ Icc 0 1, ‖B t‖ ≤ M) →
    (∀ t ≥ 1, ‖B t‖ ≤ C*(1+t)^(-m)) →
    ContDiffOn ℝ 1 z (Ici 0) →
    (∀ i r, 0 ≤ r → AbsolutelyContinuousOnInterval (fun t => dz t i) 0 r) →
    (∀ t > 0, HasDerivAt z (dz t) t) →
    (∀ i, ∀ᵐ t : ℝ, 0<t → HasDerivAt (fun t => dz t i)
      ((B t (z t)+h t) i-dz t i/t) t) →
    (∀ R ≥ 0, ∃ A : ℝ, ∀ t ∈ Icc 0 R, ‖h t‖ ≤ A) →
    IntegrableOn (fun t => radialSourceWeight t*‖h t‖) (Ioi 0) →
    ((∑ i : Fin n, radialLogNorm (fun r => z r i)) ≤
      C_B*(‖z 0‖+∫ t in Ioi 0,radialSourceWeight t*‖h t‖)) ∧
    ∃ γ η : Fin n → ℝ, Tendsto (fun r => r • deriv z r) atTop (𝓝 γ) ∧
      Tendsto (fun r => z r-Real.log r • γ-η) atTop (𝓝 0) := by
  let A := max C (M*(2:ℝ)^m)
  let b : ℝ → ℝ := fun t => A*(1+t)^(-m)
  let K := ∫ t in Ioi 0,radialSourceWeight t*radialLogWeight t*b t
  have hA : 0 ≤ A := hC.trans (le_max_left _ _)
  have hb : ContinuousOn b (Ici 0) := by
    apply continuousOn_const.mul
    exact (continuousOn_const.add continuousOn_id).rpow_const (fun t ht => Or.inl (by
      change 0 ≤ t at ht
      dsimp
      linarith))
  have hb0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ b t := by
    exact mul_nonneg hA (Real.rpow_nonneg (by linarith) _)
  have hk : IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*b t) (Ioi 0) :=
    radial_decay_kernel_mul_integrable hm
  have hK : 0 ≤ K := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg (radialSourceWeight_nonneg (le_of_lt ht))
      (radialLogWeight_pos (le_of_lt ht)).le) (hb0 t (le_of_lt ht))
  refine ⟨n*(Real.exp K*(1+K)+1),?_,?_⟩
  · have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  · intro B z dz h hlocal htail hz hdz hd hde hhloc hh
    have hB : ∀ t ≥ 0, ‖B t‖ ≤ b t :=
      (global_power_majorant hM hC (show 0 ≤ m by linarith) hlocal htail).2
    exact weak_matrix_initial_value_estimate hz hdz hd hde hb hb0 hB hhloc hh hk

end PlanarRadial

#print axioms PlanarRadial.radial_initial_value_estimate
