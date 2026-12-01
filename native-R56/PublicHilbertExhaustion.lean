import Mathlib

set_option linter.deprecated false
namespace PublicHilbertExhaustion

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The span of the first `n` vectors of the given Hilbert basis. -/
def U (b : HilbertBasis ℕ ℝ H) (n : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range (fun i : Fin n => b (i : ℕ)))

instance finiteDimensional_U (b : HilbertBasis ℕ ℝ H) (n : ℕ) :
    FiniteDimensional ℝ (U b n) := by
  unfold U
  have h := Set.finite_range (fun i : Fin n => b (i : ℕ))
  exact FiniteDimensional.span_of_finite ℝ h

theorem finrank_U (b : HilbertBasis ℕ ℝ H) (n : ℕ) :
    Module.finrank ℝ (U b n) = n := by
  have hi : LinearIndependent ℝ (fun i : Fin n => b (i : ℕ)) :=
    b.orthonormal.linearIndependent.comp (fun i : Fin n => (i : ℕ))
      Fin.val_injective
  unfold U
  simpa only [Fintype.card_fin] using finrank_span_eq_card hi

theorem monotone_U (b : HilbertBasis ℕ ℝ H) : Monotone (U b) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro x ⟨i, rfl⟩
  exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, rfl⟩

private theorem basis_mem_U (b : HilbertBasis ℕ ℝ H) (k : ℕ) :
    b k ∈ U b (k + 1) :=
  Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩

private theorem mem_some_U (b : HilbertBasis ℕ ℝ H) {x : H}
    (hx : x ∈ Submodule.span ℝ (Set.range b)) : ∃ n, x ∈ U b n := by
  refine Submodule.span_induction
    (p := fun x _ => ∃ n, x ∈ U b n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    exact ⟨k + 1, basis_mem_U b k⟩
  · exact ⟨0, (U b 0).zero_mem⟩
  · intro x y _ _ hx hy
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨max m n, (U b (max m n)).add_mem
      (monotone_U b (le_max_left m n) hm)
      (monotone_U b (le_max_right m n) hn)⟩
  · intro a x _ hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, (U b n).smul_mem a hn⟩

private theorem dense_basis_span (b : HilbertBasis ℕ ℝ H) :
    Dense (Submodule.span ℝ (Set.range b) : Set H) := by
  intro x
  change x ∈ (Submodule.span ℝ (Set.range b)).topologicalClosure
  rw [b.dense_span]
  trivial

theorem topologicalClosure_iSup_U (b : HilbertBasis ℕ ℝ H) :
    (⨆ n : ℕ, U b n).topologicalClosure = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ closure ((⨆ n : ℕ, U b n : Submodule ℝ H) : Set H)
  apply closure_mono _ (dense_basis_span b x)
  intro y hy
  obtain ⟨n, hn⟩ := mem_some_U b hy
  exact (le_iSup (U b) n) hn

/-- Strong convergence means convergence in the norm of `H` at every `x`. -/
theorem tendsto_starProjection_U (b : HilbertBasis ℕ ℝ H) (x : H) :
    Filter.Tendsto (fun n : ℕ => (U b n).starProjection x)
      Filter.atTop (nhds x) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hclose := dense_basis_span b x
  obtain ⟨y, hy, hxy⟩ :=
    Metric.mem_closure_iff.mp hclose (ε / 2) (by positivity)
  have hyx : ‖y - x‖ < ε / 2 := by
    simpa only [← dist_eq_norm, dist_comm] using hxy
  obtain ⟨N, hN⟩ := mem_some_U b hy
  refine ⟨N, ?_⟩
  intro n hn
  have hym : y ∈ U b n := monotone_U b hn hN
  let P := (U b n).starProjection
  have hfix : P y = y := by
    change (U b n).starProjection y = y
    exact Submodule.starProjection_eq_self_iff.mpr hym
  have hcontract : ‖P (x - y)‖ ≤ ‖x - y‖ := by
    change ‖(U b n).starProjection (x - y)‖ ≤ ‖x - y‖
    exact Submodule.norm_starProjection_apply_le (U b n) (x-y)
  have hsub : P x - x = P (x - y) + (y - x) := by
    rw [map_sub, hfix]
    abel
  rw [dist_eq_norm]
  change ‖P x - x‖ < ε
  rw [hsub]
  calc
    ‖P (x - y) + (y - x)‖ ≤ ‖P (x - y)‖ + ‖y - x‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖y - x‖ := add_le_add hcontract le_rfl
    _ < ε := by rw [norm_sub_rev x y]; linarith

end

end PublicHilbertExhaustion
