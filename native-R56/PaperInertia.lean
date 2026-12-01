import Mathlib

set_option linter.deprecated false
namespace PlanarArxiv.InertiaStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def StrictlyNegative (A : H →L[ℝ] H) (V : Submodule ℝ H) : Prop :=
  ∀ x : H, x ∈ V → x ≠ 0 → inner ℝ (A x) x < 0

def StrictlyPositive (A : H →L[ℝ] H) (V : Submodule ℝ H) : Prop :=
  ∀ x : H, x ∈ V → x ≠ 0 → 0 < inner ℝ (A x) x

theorem abs_form_sub_le (A F : H →L[ℝ] H) (x : H) :
    |inner ℝ ((A - F) x) x| ≤ ‖A - F‖ * ‖x‖ ^ 2 := by
  calc
    |inner ℝ ((A - F) x) x| ≤ ‖(A - F) x‖ * ‖x‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (‖A - F‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right ((A - F).le_opNorm x) (norm_nonneg x)
    _ = ‖A - F‖ * ‖x‖ ^ 2 := by ring

theorem stable_signs {N : Submodule ℝ H} {A F : H →L[ℝ] H} {ε : ℝ}
    (hneg : ∀ x : H, x ∈ N → inner ℝ (F x) x ≤ -(ε * ‖x‖ ^ 2))
    (hpos : ∀ x : H, x ∈ N.orthogonal → ε * ‖x‖ ^ 2 ≤ inner ℝ (F x) x)
    (hclose : ‖A - F‖ < ε) :
    StrictlyNegative A N ∧ StrictlyPositive A N.orthogonal := by
  have error_bound (x : H) (hx : x ≠ 0) :
      |inner ℝ (A x) x - inner ℝ (F x) x| < ε * ‖x‖ ^ 2 := by
    have h := abs_form_sub_le A F x
    change |inner ℝ (A x - F x) x| ≤ ‖A - F‖ * ‖x‖ ^ 2 at h
    rw [inner_sub_left] at h
    exact h.trans_lt (mul_lt_mul_of_pos_right hclose
      (pow_pos (norm_pos_iff.mpr hx) 2))
  constructor
  · intro x hx hx0
    have h := (abs_lt.mp (error_bound x hx0)).2
    linarith only [h, hneg x hx]
  · intro x hx hx0
    have h := (abs_lt.mp (error_bound x hx0)).1
    linarith only [h, hpos x hx]

theorem finiteDimensional_and_finrank_le_of_strictlyNegative
    {N V : Submodule ℝ H} [FiniteDimensional ℝ N] {A : H →L[ℝ] H}
    (hpos : StrictlyPositive A N.orthogonal) (hneg : StrictlyNegative A V) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Module.finrank ℝ N := by
  let : CompleteSpace N := FiniteDimensional.complete ℝ N
  let projection : V →ₗ[ℝ] N :=
    N.orthogonalProjectionOnto.toLinearMap.comp V.subtype
  have eq_zero_of_map_eq_zero (v : V) (hv : projection v = 0) : v = 0 := by
    change N.orthogonalProjectionOnto (v : H) = 0 at hv
    have hvOrth : (v : H) ∈ N.orthogonal :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := N)).mp hv
    apply Subtype.ext
    change (v : H) = 0
    by_contra hv0
    exact (lt_asymm (hpos v hvOrth hv0)) (hneg v v.property hv0)
  have hinj : Function.Injective projection := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply eq_zero_of_map_eq_zero
    rw [map_sub, hvw, sub_self]
  let : FiniteDimensional ℝ V := FiniteDimensional.of_injective projection hinj
  exact ⟨inferInstance, projection.finrank_le_finrank_of_injective hinj⟩

theorem negative_index_stability
    {N : Submodule ℝ H} [FiniteDimensional ℝ N]
    {A F : H →L[ℝ] H} {ε : ℝ}
    (hneg : ∀ x : H, x ∈ N → inner ℝ (F x) x ≤ -(ε * ‖x‖ ^ 2))
    (hpos : ∀ x : H, x ∈ N.orthogonal → ε * ‖x‖ ^ 2 ≤ inner ℝ (F x) x)
    (hclose : ‖A - F‖ < ε) :
    StrictlyNegative A N ∧ StrictlyPositive A N.orthogonal ∧
      (∀ V : Submodule ℝ H, StrictlyNegative A V →
        FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Module.finrank ℝ N) ∧
      IsGreatest {d : ℕ | ∃ V : Submodule ℝ H,
        StrictlyNegative A V ∧ Module.finrank ℝ V = d} (Module.finrank ℝ N) := by
  obtain ⟨hAN, hAOrth⟩ := stable_signs hneg hpos hclose
  have hbound (V : Submodule ℝ H) (hV : StrictlyNegative A V) :
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Module.finrank ℝ N :=
    finiteDimensional_and_finrank_le_of_strictlyNegative hAOrth hV
  refine ⟨hAN, hAOrth, hbound, ⟨⟨N, hAN, rfl⟩, ?_⟩⟩
  rintro d ⟨V, hV, rfl⟩
  exact (hbound V hV).2

theorem eventually_negative_index_stability
    {N : Submodule ℝ H} [FiniteDimensional ℝ N]
    {A : ℕ → H →L[ℝ] H} {F : H →L[ℝ] H} {ε : ℝ}
    (hε : 0 < ε)
    (hneg : ∀ x : H, x ∈ N → inner ℝ (F x) x ≤ -(ε * ‖x‖ ^ 2))
    (hpos : ∀ x : H, x ∈ N.orthogonal → ε * ‖x‖ ^ 2 ≤ inner ℝ (F x) x)
    (hA : Filter.Tendsto A Filter.atTop (nhds F)) :
    ∀ᶠ n in Filter.atTop,
      StrictlyNegative (A n) N ∧ StrictlyPositive (A n) N.orthogonal ∧
        (∀ V : Submodule ℝ H, StrictlyNegative (A n) V →
          FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Module.finrank ℝ N) ∧
        IsGreatest {d : ℕ | ∃ V : Submodule ℝ H,
          StrictlyNegative (A n) V ∧ Module.finrank ℝ V = d}
          (Module.finrank ℝ N) := by
  have hnear : ∀ᶠ n in Filter.atTop, dist (A n) F < ε :=
    Metric.tendsto_nhds.mp hA ε hε
  filter_upwards [hnear] with n hn
  exact negative_index_stability hneg hpos (by simpa only [dist_eq_norm] using hn)

end PlanarArxiv.InertiaStability
