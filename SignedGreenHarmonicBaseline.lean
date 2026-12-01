import SignedGreenSmoothHarmonicActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem harmonic_mollified_baseline_bounds {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      (closure Ω ⊆ closedBall (0 : E) R) ∧
      ∀ (N : E → ℝ), ContDiff ℝ 1 N →
      ∀ B H α : ℝ, 0 ≤ B → 0 ≤ H → 0 ≤ α → α ≤ 1 →
      (∀ y, |N y| ≤ B) →
      (∀ y ∈ closedBall (0 : E) (R+1), ∀ z ∈ closedBall (0 : E) (R+1),
        ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α) →
      ∀ U : E → ℝ, ContDiffOn ℝ 2 U (closure Ω) → HarmonicOnNhd U Ω →
      EqOn U (mollified N 1) (frontier Ω) →
      ∀ x ∈ closure Ω, |U x|+‖fderivWithin ℝ U (closure Ω) x‖ ≤ C*(B+H) := by
  obtain ⟨K,hK,A,hA,hAb⟩ := finite_C4_uniform_harmonic_lifting_bound hΩ hΩb hgraph
    (α := (3:ℝ)/4) (by norm_num) (by norm_num)
  obtain ⟨R,hR,hRb⟩ := (hK.union hΩb.isCompact_closure).isBounded.subset_closedBall_lt 0 (0:E)
  obtain ⟨D,hD,hDb⟩ := mollified_four_jets
  refine ⟨R,2*(A*D),hR,by positivity,fun x hx => hRb (Or.inr hx),?_⟩
  intro N hN B H α hB hH hα hα1 hb hh U hU hUH hUb x hx
  have hRK (y : E) (hy : y ∈ K) : ‖y‖ ≤ R := by
    simpa only [mem_closedBall_zero_iff] using hRb (Or.inl hy)
  have hfour (y : E) (hy : y ∈ K) (j : ℕ) (hj : j ≤ 4) :
      ‖iteratedFDeriv ℝ j (mollified N 1) y‖ ≤ D*(B+H) := by
    simpa only [Real.one_rpow,inv_one,one_pow,mul_one] using
      hDb N hN R 1 B H α (by norm_num) (by norm_num) hB hH hα hα1 hb hh y (hRK y hy) j hj
  have hc4 : ContDiff ℝ 4 (mollified N 1) :=
    (mollified_contDiff hN.continuous (by norm_num)).of_le (by norm_cast)
  have hres := hAb _ hc4 (D*(B+H)) (by positivity) hfour U hU hUH hUb
  have h0 := (hres 0 (by omega)).1 x hx
  have h1 := (hres 1 (by omega)).1 x hx
  rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h0
  rw [norm_iteratedFDerivWithin_one U (finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph x hx)] at h1
  nlinarith

end RadialPower.SignedGreen
