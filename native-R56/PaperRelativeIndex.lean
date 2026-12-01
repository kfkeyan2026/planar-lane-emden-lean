import Mathlib
import PaperPositiveGap
import PaperInertia
import PaperGalerkin

set_option linter.deprecated false
namespace PlanarArxiv.PaperRelativeIndex

open PlanarArxiv.InertiaStability PlanarArxiv.Galerkin

/-- The dimensions attained by strictly negative subspaces of a real form. -/
def negativeDimensions {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → ℝ) : Set ℕ :=
  {d | ∃ V : Submodule ℝ E, StrictlyNegativeOn q V ∧ Module.finrank ℝ V = d}

section Stability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

theorem eventually_same_negative_index
    (K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (F : H →L[ℝ] H) (hF : ∀ x, F x = x + K x)
    (hsymK : ∀ x y, inner ℝ (K x) y = inner ℝ x (K y))
    (hker : ∀ x, F x = 0 → x = 0)
    (A : ℕ → H →L[ℝ] H) (hA : Filter.Tendsto A Filter.atTop (nhds F)) :
    ∃ d : ℕ,
      IsGreatest (negativeDimensions (fun x => inner ℝ (F x) x)) d ∧
      (∀ᶠ n in Filter.atTop,
        IsGreatest (negativeDimensions (fun x => inner ℝ (A n x) x)) d) := by
  obtain ⟨N, hfin, _, _, _, ε, δ, hε, hδ, hneg, hpos⟩ :=
    PlanarArxiv.PaperPositiveGap.exists_coercive_orthogonal_split
      K hK F hF hsymK hker
  let : FiniteDimensional ℝ N := hfin
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  have hneg' (x : H) (hx : x ∈ N) :
      inner ℝ (F x) x ≤ -(η * ‖x‖ ^ 2) :=
    (hneg x hx).trans
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ε δ) (sq_nonneg _)))
  have hpos' (x : H) (hx : x ∈ N.orthogonal) :
      η * ‖x‖ ^ 2 ≤ inner ℝ (F x) x :=
    (mul_le_mul_of_nonneg_right (min_le_right ε δ) (sq_nonneg _)).trans (hpos x hx)
  have hself : ‖F - F‖ < η := by simpa using hη
  refine ⟨Module.finrank ℝ N,
    (negative_index_stability hneg' hpos' hself).2.2.2, ?_⟩
  filter_upwards [eventually_negative_index_stability hη hneg' hpos' hA] with n hn
  exact hn.2.2.2

end Stability

/-- A form inequality transports negative subspaces through a linear map.
Negativity forces the map to be injective on each such subspace. -/
theorem negativeDimensions_subset_of_le
    {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
    (q : E → ℝ) (r : D → ℝ) (T : E →ₗ[ℝ] D)
    (hr0 : r 0 = 0) (hle : ∀ x, r (T x) ≤ q x) :
    negativeDimensions q ⊆ negativeDimensions r := by
  rintro d ⟨V, hV, rfl⟩
  let L : V →ₗ[ℝ] D := T.comp V.subtype
  have hzero (v : V) (hv : L v = 0) : v = 0 := by
    apply Subtype.ext
    change (v : E) = 0
    by_contra hv0
    have h := (hle (v : E)).trans_lt (hV (v : E) v.property hv0)
    change T (v : E) = 0 at hv
    rw [hv, hr0] at h
    exact (lt_irrefl 0) h
  have hinj : Function.Injective L := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hvw, sub_self]
  refine ⟨L.range, ?_, (LinearEquiv.ofInjective L hinj).finrank_eq.symm⟩
  intro y hy hy0
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
  have hv0 : (v : E) ≠ 0 := by
    intro hv
    have hv' : v = 0 := Subtype.ext hv
    exact hy0 (by rw [hv', map_zero])
  exact (hle (v : E)).trans_lt (hV (v : E) v.property hv0)

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem negativeDimensions_eq_restricted
    (U : Submodule ℝ H) [CompleteSpace U]
    (A : H →L[ℝ] H)
    (hA : ∀ x : H, inner ℝ (A x) x =
      inner ℝ (A (U.starProjection x)) (U.starProjection x) +
        ‖x - U.starProjection x‖ ^ 2) :
    negativeDimensions (fun x : H => inner ℝ (A x) x) =
      negativeDimensions (fun u : U => inner ℝ (A (u : H)) (u : H)) := by
  apply Set.Subset.antisymm
  · apply negativeDimensions_subset_of_le _ _
      U.orthogonalProjectionOnto.toLinearMap
    · simp
    · intro x
      change inner ℝ (A (U.starProjection x)) (U.starProjection x) ≤
        inner ℝ (A x) x
      rw [hA x]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · exact negativeDimensions_subset_of_le _ _ U.subtype
      (by simp) (fun _ => le_rfl)

theorem isGreatest_negativeDimensions_restricted_iff
    (U : Submodule ℝ H) [FiniteDimensional ℝ U]
    (A : H →L[ℝ] H)
    (hA : ∀ x : H, inner ℝ (A x) x =
      inner ℝ (A (U.starProjection x)) (U.starProjection x) +
        ‖x - U.starProjection x‖ ^ 2)
    (d : ℕ) :
    IsGreatest (negativeDimensions (fun x : H => inner ℝ (A x) x)) d ↔
      IsGreatest
        (negativeDimensions (fun u : U => inner ℝ (A (u : H)) (u : H))) d := by
  let : CompleteSpace U := FiniteDimensional.complete ℝ U
  rw [negativeDimensions_eq_restricted U A hA]

end Projection

section Galerkin

variable {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

theorem isGreatest_negativeDimensions_galerkin
    (q : X → ℝ) (p : Y → ℝ) (B : X →ₗ[ℝ] Y) (Q : X × Y → ℝ)
    (hq0 : q 0 = 0) (hp0 : p 0 = 0)
    (hp : ∀ y : Y, y ≠ 0 → 0 < p y)
    (hQ : ∀ z : X × Y, Q z = q z.1 - p (z.2 + B z.1))
    {d : ℕ} (hd : IsGreatest (negativeDimensions q) d) :
    IsGreatest (negativeDimensions Q) (Module.finrank ℝ Y + d) := by
  obtain ⟨W, hW, hdim⟩ := hd.1
  obtain ⟨V, hV, hVdim⟩ :=
    galerkin_negative_finrank_lower q p B Q hq0 hp0 hp hQ W hW
  refine ⟨⟨V, hV, hVdim.trans (congrArg (Module.finrank ℝ Y + ·) hdim)⟩, ?_⟩
  rintro m ⟨V', hV', rfl⟩
  obtain ⟨W', hW', hbound⟩ :=
    galerkin_negative_finrank_upper q p B Q hp0 hQ V' hV'
  exact hbound.trans
    (Nat.add_le_add_left (hd.2 ⟨W', hW', rfl⟩) (Module.finrank ℝ Y))

end Galerkin

section Hessian

variable {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- The Hessian is represented on its finite projection subspace in block
coordinates, with `U` the block eliminated by square completion. -/
theorem isGreatest_hessian_negative_index
    (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (U : Submodule ℝ G) [FiniteDimensional ℝ U]
    (A : H →L[ℝ] H) (e : (X × U) ≃ₗ[ℝ] S)
    (q : X → ℝ) (p : U → ℝ) (B : X →ₗ[ℝ] U)
    (hA : ∀ x : H, inner ℝ (A x) x =
      inner ℝ (A (S.starProjection x)) (S.starProjection x) +
        ‖x - S.starProjection x‖ ^ 2)
    (hblock : ∀ z : X × U,
      inner ℝ (A (e z : H)) (e z : H) = q z.1 - p (z.2 + B z.1))
    (hq0 : q 0 = 0) (hp0 : p 0 = 0)
    (hp : ∀ u : U, u ≠ 0 → 0 < p u)
    {d : ℕ} (hd : IsGreatest (negativeDimensions q) d) :
    IsGreatest (negativeDimensions (fun x : H => inner ℝ (A x) x))
      (Module.finrank ℝ U + d) := by
  let r : S → ℝ := fun s => inner ℝ (A (s : H)) (s : H)
  let Q : X × U → ℝ := fun z => r (e z)
  have hr0 : r 0 = 0 := by simp [r]
  have hQ0 : Q 0 = 0 := by simpa [Q] using hr0
  have hcoords : negativeDimensions Q = negativeDimensions r := by
    apply Set.Subset.antisymm
    · exact negativeDimensions_subset_of_le Q r e.toLinearMap hr0 (fun _ => le_rfl)
    · refine negativeDimensions_subset_of_le r Q e.symm.toLinearMap hQ0 ?_
      intro s
      change r (e (e.symm s)) ≤ r s
      rw [e.apply_symm_apply]
  have hfinite : IsGreatest (negativeDimensions Q) (Module.finrank ℝ U + d) :=
    isGreatest_negativeDimensions_galerkin q p B Q hq0 hp0 hp hblock hd
  rw [hcoords] at hfinite
  exact (isGreatest_negativeDimensions_restricted_iff S A hA _).mpr hfinite

end Hessian

end PlanarArxiv.PaperRelativeIndex
