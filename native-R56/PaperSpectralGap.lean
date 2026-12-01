import Mathlib
import PaperReverseSchur
import PaperInertia

set_option linter.deprecated false
namespace PlanarArxiv.PaperSpectralGap

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def NegativeInvariant (F : H →L[ℝ] H) (V : Submodule ℝ H) : Prop :=
  (∀ x ∈ V, F x ∈ V) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ V, ⟪F x, x⟫_ℝ ≤ -(ε * ‖x‖ ^ 2)

private theorem exists_max_finrank_negativeInvariant
    (K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (F : H →L[ℝ] H) (hF : ∀ x, F x = x + K x) :
    ∃ N : Submodule ℝ H, NegativeInvariant F N ∧ FiniteDimensional ℝ N ∧
      ∀ V : Submodule ℝ H, NegativeInvariant F V →
        FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Module.finrank ℝ N := by
  obtain ⟨b, hb⟩ :=
    ReverseSchur.uniform_finrank_nonpositive_of_compact K hK F hF
  have bounded (V : Submodule ℝ H) (hV : NegativeInvariant F V) :
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ b := by
    obtain ⟨ε, hε, hneg⟩ := hV.2
    apply hb V
    intro x hx
    exact (hneg x hx).trans (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
  have hbot : NegativeInvariant F (⊥ : Submodule ℝ H) := by
    constructor
    · intro x hx
      have hx0 : x = 0 := by simpa using hx
      simp [hx0]
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx
      have hx0 : x = 0 := by simpa using hx
      simp [hx0]
  let P : ℕ → Prop := fun d =>
    ∀ V : Submodule ℝ H, NegativeInvariant F V → Module.finrank ℝ V ≤ d
  have hex : ∃ d, P d := ⟨b, fun V hV => (bounded V hV).2⟩
  classical
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  have hatt : ∃ V : Submodule ℝ H, NegativeInvariant F V ∧ Module.finrank ℝ V = d := by
    by_cases hz : d = 0
    · exact ⟨⊥, hbot, by simp [hz]⟩
    · by_contra! h
      have hprev : P (d - 1) := by
        intro V hV
        have hle := hd V hV
        have hne := h V hV
        omega
      have hmin : d ≤ d - 1 := Nat.find_min' hex hprev
      omega
  obtain ⟨N, hN, hrank⟩ := hatt
  refine ⟨N, hN, (bounded N hN).1, ?_⟩
  intro V hV
  exact ⟨(bounded V hV).1, hrank ▸ hd V hV⟩

private theorem negativeInvariant_sup_span
    {F : H →L[ℝ] H}
    (hsym : ∀ x y, ⟪F x, y⟫_ℝ = ⟪x, F y⟫_ℝ)
    {N : Submodule ℝ H} (hN : NegativeInvariant F N)
    {u : H} (hu : u ∈ N.orthogonal) {lam : ℝ} (hlam : lam < 0)
    (heig : F u = lam • u) :
    NegativeInvariant F (N ⊔ Submodule.span ℝ ({u} : Set H)) := by
  let L := Submodule.span ℝ ({u} : Set H)
  have huL : u ∈ L := Submodule.subset_span (by simp)
  have horth (v : H) (hv : v ∈ N) : ⟪v, u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal N u).mp hu v hv
  obtain ⟨δ, hδ, hneg⟩ := hN.2
  refine ⟨?_, min δ (-lam), lt_min hδ (neg_pos.mpr hlam), ?_⟩
  · intro x hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_add, map_smul, heig]
    exact Submodule.add_mem _
      ((show N ≤ N ⊔ L from le_sup_left) (hN.1 v hv))
      ((show L ≤ N ⊔ L from le_sup_right) (L.smul_mem a (L.smul_mem lam huL)))
  · intro x hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h1 : ⟪F v, a • u⟫_ℝ = 0 := by
      rw [real_inner_smul_right, horth (F v) (hN.1 v hv), mul_zero]
    have h2 : ⟪F (a • u), v⟫_ℝ = 0 := by
      calc
        ⟪F (a • u), v⟫_ℝ = ⟪a • u, F v⟫_ℝ := hsym (a • u) v
        _ = ⟪F v, a • u⟫_ℝ := real_inner_comm _ _
        _ = 0 := h1
    have h3 : F (a • u) = lam • (a • u) := by
      rw [map_smul, heig, smul_comm a lam u]
    have h4 : ⟪v, a • u⟫_ℝ = 0 := by
      rw [real_inner_smul_right, horth v hv, mul_zero]
    have h5 : ⟪a • u, v⟫_ℝ = 0 := by
      calc
        ⟪a • u, v⟫_ℝ = ⟪v, a • u⟫_ℝ := real_inner_comm _ _
        _ = 0 := h4
    have hnorm : ‖v + a • u‖ ^ 2 = ‖v‖ ^ 2 + ‖a • u‖ ^ 2 := by
      calc
        ‖v + a • u‖ ^ 2 = ⟪v + a • u, v + a • u⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ‖v‖ ^ 2 + ‖a • u‖ ^ 2 := by
          simp only [inner_add_left, inner_add_right, h4, h5, add_zero, zero_add,
            real_inner_self_eq_norm_sq]
    rw [map_add]
    simp only [inner_add_left, inner_add_right, h1, h2, add_zero, zero_add]
    rw [h3, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, mul_add]
    have hvε := mul_le_mul_of_nonneg_right (min_le_left δ (-lam))
      (sq_nonneg ‖v‖)
    have hwε := mul_le_mul_of_nonneg_right (min_le_right δ (-lam))
      (sq_nonneg ‖a • u‖)
    linarith only [hneg v hv, hvε, hwε]

/-- There is a finite-dimensional, uniformly negative invariant subspace
whose orthogonal complement is invariant and has only positive eigenvalues. -/
theorem exists_negative_gap_and_positive_complement_eigenvalues
    (K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (F : H →L[ℝ] H) (hF : ∀ x, F x = x + K x)
    (hsymK : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    (hker : ∀ x, F x = 0 → x = 0) :
    ∃ N : Submodule ℝ H, FiniteDimensional ℝ N ∧
      (∀ x ∈ N, F x ∈ N) ∧
      (∀ x ∈ N.orthogonal, F x ∈ N.orthogonal) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ N, ⟪F x, x⟫_ℝ ≤ -(ε * ‖x‖ ^ 2)) ∧
      ∀ u ∈ N.orthogonal, u ≠ 0 → ∀ lam : ℝ, F u = lam • u → 0 < lam := by
  have hsym (x y : H) : ⟪F x, y⟫_ℝ = ⟪x, F y⟫_ℝ := by
    rw [hF x, hF y, inner_add_left, inner_add_right, hsymK x y]
  obtain ⟨N, hN, hfin, hmax⟩ := exists_max_finrank_negativeInvariant K hK F hF
  refine ⟨N, hfin, hN.1, ?_, hN.2, ?_⟩
  · intro x hx
    apply (Submodule.mem_orthogonal N (F x)).mpr
    intro y hy
    calc
      ⟪y, F x⟫_ℝ = ⟪F y, x⟫_ℝ := (hsym y x).symm
      _ = 0 := (Submodule.mem_orthogonal N x).mp hx (F y) (hN.1 y hy)
  · intro u hu hu0 lam heig
    have hlam0 : lam ≠ 0 := by
      intro hzero
      apply hu0
      apply hker
      simpa [hzero] using heig
    by_contra! hlam
    have hlt : lam < 0 := lt_of_le_of_ne hlam hlam0
    let L := Submodule.span ℝ ({u} : Set H)
    let V : Submodule ℝ H := N ⊔ L
    have hV : NegativeInvariant F V := negativeInvariant_sup_span hsym hN hu hlt heig
    obtain ⟨hfinV, hrank⟩ := hmax V hV
    have hnot : u ∉ N := by
      intro huN
      have hself : ⟪u, u⟫_ℝ = 0 := (Submodule.mem_orthogonal N u).mp hu u huN
      rw [real_inner_self_eq_norm_sq] at hself
      exact (ne_of_gt (pow_pos (norm_pos_iff.mpr hu0) 2)) hself
    have huL : u ∈ L := Submodule.subset_span (by simp)
    have huV : u ∈ V := (show L ≤ V from le_sup_right) huL
    have hproper : N < V := by
      apply lt_of_le_of_ne le_sup_left
      intro heq
      exact hnot (heq.symm ▸ huV)
    let _ : FiniteDimensional ℝ V := hfinV
    have hltRank : Module.finrank ℝ N < Module.finrank ℝ V := by
      exact Submodule.finrank_lt_finrank_of_lt hproper
    exact (not_lt_of_ge hrank) hltRank

end PlanarArxiv.PaperSpectralGap
