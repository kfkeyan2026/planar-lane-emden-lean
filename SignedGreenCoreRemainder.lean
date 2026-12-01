import SignedGreenCoreCutoff
import SignedGreenCutoffRemainder

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace RadialPower.SignedGreen

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_original_domain_source_splitting
    {I : Type*} [Finite I]
    {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hK : IsClosed K)
    (ξ : I → Plane)
    (hξΩ : ∀ i, ξ i ∈ Ω)
    (hξK : ∀ i, ξ i ∉ K)
    (f : ℕ → Plane → ℝ)
    (hf : ∀ n, MemLp (f n) ∞ (volume.restrict Ω))
    (hsmall : ∀ r : ℝ, 0 < r →
      Tendsto
        (fun n =>
          (eLpNorm (f n) ∞
            (volume.restrict (Ω \ (⋃ i, ball (ξ i) r)))).toReal)
        atTop (𝓝 0)) :
    ∃ χ : Plane → ℝ,
      Continuous χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ Ω ∧
      Disjoint K (tsupport χ) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ n, MemLp (fun x => (1 - χ x) * f n x) ∞
        (volume.restrict Ω)) ∧
      Tendsto
        (fun n =>
          (eLpNorm (fun x => (1 - χ x) * f n x) ∞
            (volume.restrict Ω)).toReal)
        atTop (𝓝 0) ∧
      (∃ r : ℝ, 0 < r ∧
        ∀ i, EqOn χ (fun _ => 1) (ball (ξ i) r)) := by
  obtain ⟨r, hr, χ, hχcont, hχcomp, hχsupp, hχdisj, hχval, hχone⟩ :=
    exists_finite_core_cutoff hΩ hK ξ hξΩ hξK
  let A : Set Plane := ⋃ i, ball (ξ i) r
  have hA : MeasurableSet A := by
    exact (isOpen_iUnion (fun i => isOpen_ball)).measurableSet
  have hrestrict :
      (volume.restrict Ω).restrict Aᶜ =
        volume.restrict (Ω \ A) := by
    rw [Measure.restrict_restrict hA.compl]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    tauto
  have hχae :
      ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ χ x ∧ χ x ≤ 1 :=
    Filter.Eventually.of_forall hχval
  have hone :
      ∀ᵐ x ∂(volume.restrict Ω), x ∈ A → χ x = 1 := by
    apply Filter.Eventually.of_forall
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hχone i hi
  have hdecay :
      Tendsto
        (fun n =>
          (eLpNorm (f n) ∞
            ((volume.restrict Ω).restrict Aᶜ)).toReal)
        atTop (𝓝 0) := by
    rw [hrestrict]
    exact hsmall r hr
  refine ⟨χ, hχcont, hχcomp, hχsupp, hχdisj, hχval, ?_, ?_,
    ⟨r, hr, hχone⟩⟩
  · intro n
    exact cutoff_remainder_memLp (volume.restrict Ω) (hf n)
      hχcont.aestronglyMeasurable hχae
  · exact cutoff_remainder_linfty_tendsto (volume.restrict Ω)
      hA f hf χ hχae hone hdecay

end RadialPower.SignedGreen
