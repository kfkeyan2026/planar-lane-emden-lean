import ProjectionClassicalHarmonicUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.Residual
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The genuine classical maximum principle gives pointwise nonnegativity
throughout the closure from the actual Poisson sign and zero boundary data. -/
theorem classical_zero_dirichlet_nonneg {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {P : V → ℝ}
    (hreg : ContDiffOn ℝ 2 P (closure Ω))
    (hb : EqOn P (fun _ => 0) (frontier Ω))
    (hsource : ∀ x ∈ Ω, 0 ≤ -Laplacian.laplacian P x) :
    ∀ x ∈ closure Ω, 0 ≤ P x := by
  have hle := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    (f := -P) (C := 0) hΩb.isCompact_closure hreg.continuousOn.neg.upperSemicontinuousOn
    (fun x hx => ((hreg x (subset_closure (hΩ.interior_eq ▸ hx))).contDiffAt
      (mem_of_superset (hΩ.mem_nhds (hΩ.interior_eq ▸ hx)) subset_closure)).neg)
    (by
      intro x hx
      rw [laplacian_neg,Pi.neg_apply]
      exact hsource x (hΩ.interior_eq ▸ hx))
    (fun x hx => by simp only [Pi.neg_apply,hb hx,neg_zero,le_refl])
  intro x hx
  have hh := hle x hx
  change -P x ≤ 0 at hh
  linarith

/-- Actual all-H01 Poisson data, classical C2 regularity, and the real
nonnegative forcing imply pointwise nonnegativity. The pointwise equation is
derived from the variational equation, not assumed. -/
theorem classical_weak_poisson_nonneg {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f P : V → ℝ}
    (hf : ContinuousOn f Ω) (hfn : ∀ x ∈ Ω, 0 ≤ f x)
    (hP : IsH01Poisson Ω f P) (hreg : ContDiffOn ℝ 2 P (closure Ω))
    (hb : EqOn P (fun _ => 0) (frontier Ω)) :
    ∀ x ∈ closure Ω, 0 ≤ P x := by
  apply classical_zero_dirichlet_nonneg hΩ hΩb hreg hb
  intro x hx
  rw [(poisson_pointwise_of_C2_representative hΩ hf hP (hreg.mono subset_closure)
    EventuallyEq.rfl x hx).1]
  exact hfn x hx

end RadialPower.Residual
