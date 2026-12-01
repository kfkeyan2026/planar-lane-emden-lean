import Mathlib

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped Topology
namespace RadialPower.SignedGreen

/-- A cutoff is genuinely constructed around a finite family of interior
cores, with compact support separated from a closed target set. -/
theorem exists_finite_core_cutoff {I : Type*} [Finite I]
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsClosed K)
    (ξ : I → E) (hξΩ : ∀ i, ξ i ∈ Ω) (hξK : ∀ i, ξ i ∉ K) :
    ∃ r : ℝ, 0 < r ∧ ∃ χ : E → ℝ,
      Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      Disjoint K (tsupport χ) ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      ∀ i, EqOn χ (fun _ => 1) (ball (ξ i) r) := by
  have hS : IsCompact (range ξ) := (finite_range ξ).isCompact
  have hSU : range ξ ⊆ Ω \ K := by
    rintro y ⟨i,rfl⟩
    exact ⟨hξΩ i,hξK i⟩
  obtain ⟨r,hr,hsub⟩ := hS.exists_cthickening_subset_open (hΩ.inter hK.isOpen_compl) hSU
  obtain ⟨χ,hone,hcomp,hsupp,hval⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hS.cthickening (hΩ.inter hK.isOpen_compl) hsub
  refine ⟨r,hr,χ,χ.continuous,hcomp,fun y hy => (hsupp hy).1,?_,hval,?_⟩
  · exact disjoint_left.mpr (fun y hy hys => (hsupp hys).2 hy)
  · intro i y hy
    exact hone ((thickening_subset_cthickening r (range ξ))
      ((ball_subset_thickening (mem_range_self i) r) hy))

end RadialPower.SignedGreen
