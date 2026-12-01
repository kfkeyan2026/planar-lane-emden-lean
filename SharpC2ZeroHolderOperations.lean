import SharpC2ZeroHolderSpace
import SharpActualJetHolderNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set
open scoped Topology NNReal ENNReal ContDiff

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis.Schauder ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {α : ℝ≥0} {Ω : Set E}
variable (hUD : UniqueDiffOn ℝ (closure Ω))

theorem c2ZeroHolderOfActualBound_norm_le
    {u : E → ℝ} {A : ℝ}
    (hA : 0 ≤ A)
    (hu : ActualC2HolderBound (α : ℝ) (closure Ω) u A)
    (hz : EqOn u (fun _ => 0) (frontier Ω)) :
    ‖c2ZeroHolderOfActualBound hUD hA hu hz‖ ≤ 2 * A := by
  change ‖(c2ZeroHolderOfActualBound hUD hA hu hz).val‖ ≤ 2 * A
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 2 * A by positivity)).mpr
  intro j
  exact actualC2HolderBound_jet_norm_le hUD hA hu (by omega) _
    (by intro x; rfl)

theorem c2ZeroHolderRepresentative_actualBound
    (J : C2ZeroHolderSpace α Ω hUD) :
    ActualC2HolderBound (α : ℝ) (closure Ω)
      (c2ZeroHolderRepresentative hUD J) ‖J‖ := by
  let u : E → ℝ := c2ZeroHolderRepresentative hUD J
  have hspec := c2ZeroHolderRepresentative_spec hUD J
  have hJ : ∀ (j : Fin 3) (x : closure Ω),
      J.val j x = iteratedFDerivWithin ℝ j.val u (closure Ω) x :=
    hspec.2.2
  have hsup (j : Fin 3) (x : E) (hx : x ∈ closure Ω) :
      ‖iteratedFDerivWithin ℝ j.val u (closure Ω) x‖ ≤ ‖J‖ := by
    rw [← hJ j ⟨x, hx⟩]
    exact (norm_boundedHolderSpace_apply_le (J.val j) ⟨x, hx⟩).trans
      (norm_le_pi_norm J.val j)
  have hholder (j : Fin 3) (x : E) (hx : x ∈ closure Ω)
      (y : E) (hy : y ∈ closure Ω) :
      ‖iteratedFDerivWithin ℝ j.val u (closure Ω) x -
        iteratedFDerivWithin ℝ j.val u (closure Ω) y‖ ≤
        ‖J‖ * dist x y ^ (α : ℝ) := by
    have hh := (boundedHolderSpace_holderWith (J.val j)).dist_le
      ⟨x, hx⟩ ⟨y, hy⟩
    change dist (J.val j ⟨x, hx⟩) (J.val j ⟨y, hy⟩) ≤
      ‖J.val j‖ * dist x y ^ (α : ℝ) at hh
    rw [hJ j ⟨x, hx⟩, hJ j ⟨y, hy⟩] at hh
    have hh' :
        ‖iteratedFDerivWithin ℝ j.val u (closure Ω) x -
          iteratedFDerivWithin ℝ j.val u (closure Ω) y‖ ≤
          ‖J.val j‖ * dist x y ^ (α : ℝ) := by
      simpa only [dist_eq_norm] using hh
    exact hh'.trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm J.val j)
        (Real.rpow_nonneg dist_nonneg _))
  refine ⟨hspec.1, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, hsup 2 x hx⟩
    · simpa using hsup 0 x hx
    · have h := hsup 1 x hx
      change ‖iteratedFDerivWithin ℝ 1 u (closure Ω) x‖ ≤ ‖J‖ at h
      simpa only [norm_iteratedFDerivWithin_one u (hUD x hx)] using h
  · intro x hx y hy
    refine ⟨?_, ?_, hholder 2 x hx y hy⟩
    · have h := hholder 0 x hx y hy
      change
        ‖iteratedFDerivWithin ℝ 0 u (closure Ω) x -
          iteratedFDerivWithin ℝ 0 u (closure Ω) y‖ ≤
          ‖J‖ * dist x y ^ (α : ℝ) at h
      simpa only [← dist_eq_norm, dist_iteratedFDerivWithin_zero] using h
    · have h := hholder 1 x hx y hy
      change
        ‖iteratedFDerivWithin ℝ 1 u (closure Ω) x -
          iteratedFDerivWithin ℝ 1 u (closure Ω) y‖ ≤
          ‖J‖ * dist x y ^ (α : ℝ) at h
      simpa only [← dist_eq_norm,
        dist_iteratedFDerivWithin_one u u (hUD x hx) (hUD y hy)] using h

theorem c2ZeroHolderValueCLM_injective :
    Function.Injective (c2ZeroHolderValueCLM (α := α) hUD) := by
  intro J K h
  apply c2ZeroHolder_value_ext hUD
  intro x
  exact congrArg
    (fun f : BoundedHolderSpace (X := closure Ω) (F := ℝ) α => f x) h

theorem c2ZeroHolderValueCLM_zero_boundary
    (J : C2ZeroHolderSpace α Ω hUD)
    (x : E) (hx : x ∈ frontier Ω) :
    c2ZeroHolderValueCLM hUD J ⟨x, frontier_subset_closure hx⟩ = 0 := by
  rw [c2ZeroHolderValueCLM_eq_representative]
  exact (c2ZeroHolderRepresentative_spec hUD J).2.1 hx

def c2ZeroHolderFamilyCLM
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ a : X,
      ActualC2HolderBound (α : ℝ) (closure Ω) (u a) (C * ‖a‖))
    (hz : ∀ a : X, EqOn (u a) (fun _ => 0) (frontier Ω)) :
    X →L[ℝ] C2ZeroHolderSpace α Ω hUD :=
  (show X →ₗ[ℝ] C2ZeroHolderSpace α Ω hUD from
    { toFun := fun a =>
        c2ZeroHolderOfActualBound hUD
          (mul_nonneg hC (norm_nonneg a)) (hB a) (hz a)
      map_add' := by
        intro a b
        apply c2ZeroHolder_value_ext hUD
        intro x
        rw [(c2ZeroHolderValueCLM hUD).map_add]
        simp only [boundedHolderSpace_add_apply,
          c2ZeroHolderOfActualBound_value]
        exact hadd a b x.property
      map_smul' := by
        intro t a
        apply c2ZeroHolder_value_ext hUD
        intro x
        rw [(c2ZeroHolderValueCLM hUD).map_smul]
        change
          c2ZeroHolderValueCLM hUD
            (c2ZeroHolderOfActualBound hUD
              (mul_nonneg hC (norm_nonneg (t • a)))
              (hB (t • a)) (hz (t • a))) x =
          t • c2ZeroHolderValueCLM hUD
            (c2ZeroHolderOfActualBound hUD
              (mul_nonneg hC (norm_nonneg a)) (hB a) (hz a)) x
        rw [c2ZeroHolderOfActualBound_value,
          c2ZeroHolderOfActualBound_value]
        exact hsmul t a x.property
    }).mkContinuous (2 * C) (by
      intro a
      change
        ‖c2ZeroHolderOfActualBound hUD
          (mul_nonneg hC (norm_nonneg a)) (hB a) (hz a)‖ ≤
          (2 * C) * ‖a‖
      simpa only [mul_assoc] using
        c2ZeroHolderOfActualBound_norm_le hUD
          (mul_nonneg hC (norm_nonneg a)) (hB a) (hz a))

@[simp]
theorem c2ZeroHolderFamilyCLM_value
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ a : X,
      ActualC2HolderBound (α : ℝ) (closure Ω) (u a) (C * ‖a‖))
    (hz : ∀ a : X, EqOn (u a) (fun _ => 0) (frontier Ω))
    (a : X) (x : closure Ω) :
    c2ZeroHolderValueCLM hUD
      (c2ZeroHolderFamilyCLM hUD u hadd hsmul hC hB hz a) x = u a x :=
  c2ZeroHolderOfActualBound_value hUD
    (mul_nonneg hC (norm_nonneg a)) (hB a) (hz a) x

@[simp]
theorem c2ZeroHolderFamilyCLM_jet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ a : X,
      ActualC2HolderBound (α : ℝ) (closure Ω) (u a) (C * ‖a‖))
    (hz : ∀ a : X, EqOn (u a) (fun _ => 0) (frontier Ω))
    (j : Fin 3) (a : X) (x : closure Ω) :
    (c2ZeroHolderFamilyCLM hUD u hadd hsmul hC hB hz a).val j x =
      iteratedFDerivWithin ℝ j.val (u a) (closure Ω) x :=
  rfl

end RadialPower.SharpSchauder
