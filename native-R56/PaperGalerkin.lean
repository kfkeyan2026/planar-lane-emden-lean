import Mathlib

set_option linter.deprecated false
namespace PlanarArxiv.Galerkin

variable {X Y : Type*}
variable [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
variable [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- Every nonzero vector in the subspace has strictly negative value. -/
def StrictlyNegativeOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (S : Submodule ℝ E) : Prop :=
  ∀ v ∈ S, v ≠ 0 → f v < 0

/-- Each negative subspace upstairs is bounded in dimension by `dim Y`
plus the dimension of a negative subspace downstairs. -/
theorem galerkin_negative_finrank_upper
    (q : X → ℝ) (p : Y → ℝ) (B : X →ₗ[ℝ] Y) (Q : X × Y → ℝ)
    (hp0 : p 0 = 0)
    (hQ : ∀ z : X × Y, Q z = q z.1 - p (z.2 + B z.1))
    (V : Submodule ℝ (X × Y)) (hV : StrictlyNegativeOn Q V) :
    ∃ W : Submodule ℝ X, StrictlyNegativeOn q W ∧
      Module.finrank ℝ V ≤ Module.finrank ℝ Y + Module.finrank ℝ W := by
  let shear : (X × Y) →ₗ[ℝ] Y :=
    LinearMap.snd ℝ X Y + B.comp (LinearMap.fst ℝ X Y)
  let S : V →ₗ[ℝ] Y := shear.comp V.subtype
  let F : S.ker →ₗ[ℝ] X :=
    (LinearMap.fst ℝ X Y).comp (V.subtype.comp S.ker.subtype)
  have shear_zero (k : S.ker) :
      ((k : V) : X × Y).2 + B ((k : V) : X × Y).1 = 0 := by
    change S (k : V) = 0
    exact LinearMap.mem_ker.mp k.property
  have hF : Function.Injective F := by
    intro a b hab
    have hx : ((a : V) : X × Y).1 = ((b : V) : X × Y).1 := hab
    have hy : ((a : V) : X × Y).2 = ((b : V) : X × Y).2 := by
      apply add_right_cancel
      calc
        ((a : V) : X × Y).2 + B ((b : V) : X × Y).1 =
            ((a : V) : X × Y).2 + B ((a : V) : X × Y).1 :=
          congrArg (fun x : X => ((a : V) : X × Y).2 + B x) hx.symm
        _ = 0 := shear_zero a
        _ = ((b : V) : X × Y).2 + B ((b : V) : X × Y).1 :=
          (shear_zero b).symm
    exact Subtype.ext (Subtype.ext (Prod.ext hx hy))
  refine ⟨F.range, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨k, rfl⟩ := LinearMap.mem_range.mp hx
    have hk0 : ((k : V) : X × Y) ≠ 0 := by
      intro hk
      apply hx0
      change ((k : V) : X × Y).1 = 0
      exact congrArg Prod.fst hk
    have hneg := hV ((k : V) : X × Y) (k : V).property hk0
    rw [hQ, shear_zero k, hp0, sub_zero] at hneg
    exact hneg
  · have hker : Module.finrank ℝ S.ker = Module.finrank ℝ F.range :=
      (LinearEquiv.ofInjective F hF).finrank_eq
    have hrange : Module.finrank ℝ S.range ≤ Module.finrank ℝ Y :=
      Submodule.finrank_le S.range
    have hdim := LinearMap.finrank_range_add_finrank_ker S
    omega

/-- Each negative subspace downstairs gives a negative subspace upstairs
whose dimension increases by exactly `dim Y`. -/
theorem galerkin_negative_finrank_lower
    (q : X → ℝ) (p : Y → ℝ) (B : X →ₗ[ℝ] Y) (Q : X × Y → ℝ)
    (hq0 : q 0 = 0) (hp0 : p 0 = 0)
    (hp : ∀ y : Y, y ≠ 0 → 0 < p y)
    (hQ : ∀ z : X × Y, Q z = q z.1 - p (z.2 + B z.1))
    (W : Submodule ℝ X) (hW : StrictlyNegativeOn q W) :
    ∃ V : Submodule ℝ (X × Y), StrictlyNegativeOn Q V ∧
      Module.finrank ℝ V = Module.finrank ℝ Y + Module.finrank ℝ W := by
  let F : (W × Y) →ₗ[ℝ] (X × Y) :=
    (W.subtype.comp (LinearMap.fst ℝ W Y)).prod (LinearMap.snd ℝ W Y)
  have hF : Function.Injective F := by
    intro a b hab
    have hx : (a.1 : X) = (b.1 : X) := congrArg Prod.fst hab
    have hy : a.2 = b.2 := congrArg (fun z : X × Y => z.2) hab
    exact Prod.ext (Subtype.ext hx) hy
  have hp_nonneg (y : Y) : 0 ≤ p y := by
    by_cases hy : y = 0
    · simp [hy, hp0]
    · exact (hp y hy).le
  refine ⟨F.range, ?_, ?_⟩
  · intro z hz hz0
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
    have hz_eq : F w = ((w.1 : X), w.2) := rfl
    rw [hz_eq] at hz0 ⊢
    rw [hQ]
    change q (w.1 : X) - p (w.2 + B (w.1 : X)) < 0
    by_cases hx : (w.1 : X) = 0
    · have hy : w.2 ≠ 0 := by
        intro hy
        apply hz0
        exact Prod.ext hx hy
      simpa [hx, hq0] using (neg_lt_zero.mpr (hp w.2 hy))
    · exact lt_of_le_of_lt (sub_le_self _ (hp_nonneg _))
        (hW (w.1 : X) w.1.property hx)
  · calc
      Module.finrank ℝ F.range = Module.finrank ℝ (W × Y) :=
        (LinearEquiv.ofInjective F hF).finrank_eq.symm
      _ = Module.finrank ℝ W + Module.finrank ℝ Y := Module.finrank_prod
      _ = Module.finrank ℝ Y + Module.finrank ℝ W := Nat.add_comm _ _

end PlanarArxiv.Galerkin
