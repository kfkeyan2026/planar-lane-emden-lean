import LargeRatioCorrectorCompactSlopes
import RadialShootingActualVariation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- Uniform finite-radius values and weighted slopes for the genuine
parameter variation. No finite-mass assumption is needed. -/
theorem actual_variation_compact_first_jet_bound {S R : ℝ}
    (hS : 0 ≤ S) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ S → ∀ sol : Solution s,
      ∀ L : LinearizedSolution sol, ∀ r ∈ Icc 0 R,
        |L.P r| + |L.Q r| + r * (|L.dP r| + |L.dQ r|) ≤ C := by
  let B := 1 + Real.exp S
  let M := Real.exp (B * R^2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < M := Real.exp_pos _
  refine ⟨M + 2*R^2*(B*M) + 1, by positivity, ?_⟩
  intro s hs sol L r hr
  have hsource (t : ℝ) (ht : t ∈ Icc 0 R) :
      |Real.exp (sol.v t)*L.Q t| + |Real.exp (sol.u t)*L.P t| ≤
        B*(|L.P t|+|L.Q t|) := by
    obtain ⟨_,_,heu,hev⟩ := actual_profile_compact_bounds hS hR sol hs ht
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
    have hv := mul_le_mul_of_nonneg_right hev (abs_nonneg (L.Q t))
    have hu := mul_le_mul_of_nonneg_right heu (abs_nonneg (L.P t))
    dsimp [B]
    nlinarith [abs_nonneg (L.P t),mul_nonneg (Real.exp_pos S).le (abs_nonneg (L.Q t))]
  have hvalue (t : ℝ) (ht : t ∈ Icc 0 R) : |L.P t|+|L.Q t| ≤ M := by
    have hh := pair_forcing_bound L.equation_P L.equation_Q hB.le (le_refl (0:ℝ)) ht.1
      (fun y hy => by simpa only [add_zero] using hsource y ⟨hy.1,hy.2.trans ht.2⟩)
    rw [L.initial_P,L.initial_Q] at hh
    simp only [abs_one,abs_zero,mul_zero,add_zero,one_mul] at hh
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by nlinarith [ht.1,ht.2] : t^2 ≤ R^2) hB.le))
  have hpair (t : ℝ) (ht : t ∈ Icc 0 R) :
      |Real.exp (sol.v t)*L.Q t| + |Real.exp (sol.u t)*L.P t| ≤ B*M :=
    (hsource t ht).trans (mul_le_mul_of_nonneg_left (hvalue t ht) hB.le)
  have hp := regular_equation_weighted_slope_bound L.equation_P hR
    (mul_nonneg hB.le hM.le)
    (fun t ht => (le_add_of_nonneg_right (abs_nonneg _)).trans (hpair t ht)) hr
  have hq := regular_equation_weighted_slope_bound L.equation_Q hR
    (mul_nonneg hB.le hM.le)
    (fun t ht => (le_add_of_nonneg_left (abs_nonneg _)).trans (hpair t ht)) hr
  have hv := hvalue r hr
  nlinarith

theorem prescribed_ratio_variation_compact_first_jet_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 1 ≤ κ → ∀ r ∈ Icc 0 R,
      let L := actualLinearizedSolution globalSolution (massRatioParameter globalSolution κ)
      |L.P r|+|L.Q r|+r*(|L.dP r|+|L.dQ r|) ≤ C := by
  have hS := (finite_mass_parameters_interval globalSolution).1
  obtain ⟨C,hC,hb⟩ := actual_variation_compact_first_jet_bound hS.le hR
  refine ⟨C,hC,?_⟩
  intro κ hκ
  have hs := (massRatioParameter_spec globalSolution (zero_lt_one.trans_le hκ)).1
  rw [(finite_mass_parameters_interval globalSolution).2] at hs
  exact hb _ (abs_lt.mpr hs).le _ _

end RadialShooting.LargeRatioCorrector
