import ProjectionGlobalOriginalHolder

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every prescribed subunit positive Holder exponent is obtained from an
actual finite Morrey exponent, with no loss of the requested exponent. -/
theorem holder_exponent_exists_morrey {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ q : ℝ,2 < q ∧ 1-2/q = α := by
  have hd : 0 < 1-α := by linarith
  refine ⟨2/(1-α),?_,?_⟩
  · apply (lt_div_iff₀ hd).2
    nlinarith
  · field_simp
    ring

/-- The uniform estimate with exactly the prescribed original alpha. All
geometry and constants still precede the source, solution and their size. -/
theorem finite_C4_global_actual_holder_alpha {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : Set E,IsCompact K ∧ ∃ C : ℝ,0 < C ∧
      ∀ f P : E → ℝ,ContDiff ℝ 2 f → ∀ M : ℝ,0 ≤ M →
        (∀ y ∈ K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
        ProjectionWeak.IsH01Poisson Ω f P → ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
        ∃ v : E → ℝ,ContDiffOn ℝ 2 v (closure Ω) ∧
          (v =ᵐ[volume.restrict Ω] P) ∧ EqOn v (fun _ => 0) (frontier Ω) ∧
          (∀ x ∈ Ω,-Laplacian.laplacian v x = f x) ∧
          ∀ n : ℕ,n ≤ 2 →
            (∀ y ∈ closure Ω,‖iteratedFDerivWithin ℝ n v (closure Ω) y‖ ≤ C*(M+w12Size hw)) ∧
            (∀ y ∈ closure Ω,∀ z ∈ closure Ω,
              ‖iteratedFDerivWithin ℝ n v (closure Ω) y-
                iteratedFDerivWithin ℝ n v (closure Ω) z‖ ≤ C*(M+w12Size hw)*dist y z^α) := by
  obtain ⟨q,hq,he⟩ := holder_exponent_exists_morrey hα hα1
  have h := finite_C4_global_actual_holder_estimate hΩ hΩb hgraph hq
  simpa only [he] using h

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
