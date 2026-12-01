import MatchingConfiguration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology
namespace RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def admissibleConfigurations (n : ℕ) (Ω : Set Plane) : Set (Fin n → Plane) :=
  {ξ | (∀ i, ξ i∈Ω) ∧ ∀ i j, i≠j → ξ i≠ξ j}

theorem admissibleConfigurations_isOpen {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω) :
    IsOpen (admissibleConfigurations n Ω) := by
  classical
  have ha : IsOpen (⋂ i : Fin n, {ξ : Fin n → Plane | ξ i∈Ω}) :=
    isOpen_iInter_of_finite (fun i => hΩ.preimage (continuous_apply i))
  have hb : IsOpen (⋂ i : Fin n, ⋂ j : Fin n,
      {ξ : Fin n → Plane | i≠j → ξ i≠ξ j}) := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i=j
    · simp only [hij,ne_eq,not_true_eq_false,IsEmpty.forall_iff,Set.ofPred_true]
      exact isOpen_univ
    · simpa [hij] using
        (isOpen_ne_fun (f := fun ξ : Fin n → Plane => ξ i)
          (g := fun ξ : Fin n → Plane => ξ j) (continuous_apply i) (continuous_apply j))
  have he : admissibleConfigurations n Ω=
      (⋂ i : Fin n, {ξ : Fin n → Plane | ξ i∈Ω}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, {ξ : Fin n → Plane | i≠j → ξ i≠ξ j}) := by
    ext ξ
    simp only [admissibleConfigurations,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [he]
  exact ha.inter hb

/-- Every compact admissible configuration family has an open admissible
neighborhood with compact closure, supporting ordinary configuration derivatives. -/
theorem compact_configuration_neighborhood {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω)
    {K : Set (Fin n → Plane)} (hK : IsCompact K) (hsub : K⊆admissibleConfigurations n Ω) :
    ∃ U : Set (Fin n → Plane), IsOpen U ∧ K⊆U ∧ IsCompact (closure U) ∧
      closure U⊆admissibleConfigurations n Ω := by
  obtain ⟨V,hV,hKV,hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have hopen := (admissibleConfigurations_isOpen hΩ).inter hV
  have hKV' : K⊆admissibleConfigurations n Ω∩V := fun ξ hξ => ⟨hsub hξ,hKV hξ⟩
  obtain ⟨U,hU,hKU,hcl⟩ := hK.exists_isOpen_closure_subset (hopen.mem_nhdsSet.mpr hKV')
  refine ⟨U,hU,hKU,?_,fun ξ hξ => (hcl hξ).1⟩
  exact hVc.of_isClosed_subset isClosed_closure
    (fun ξ hξ => subset_closure ((hcl hξ).2))

end RadialPower.Matching
