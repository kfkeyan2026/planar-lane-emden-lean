import SharpClosedDomainFullHolderBound
import SharpHolderLinearComposition

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set
open scoped Topology NNReal ENNReal ContDiff

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis.Schauder ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

abbrev C2JetTriple (α : ℝ≥0) (Ω : Set E) :=
  ∀ j : Fin 3,
    BoundedHolderSpace (X := closure Ω)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin j.val => E) ℝ) α

def c2ZeroJetSubmodule (α : ℝ≥0) (Ω : Set E)
    (hUD : UniqueDiffOn ℝ (closure Ω)) : Submodule ℝ (C2JetTriple α Ω) :=
  { carrier := {J | ∃ u : E → ℝ,
      ContDiffOn ℝ 2 u (closure Ω) ∧
      EqOn u (fun _ => 0) (frontier Ω) ∧
      ∀ (j : Fin 3) (x : closure Ω),
        J j x = iteratedFDerivWithin ℝ j.val u (closure Ω) x}
    zero_mem' := by
      refine ⟨fun _ => 0, contDiff_const.contDiffOn, ?_, ?_⟩
      · intro x hx
        rfl
      · intro j x
        simp
    add_mem' := by
      intro J K hJ hK
      rcases hJ with ⟨u, hu, hzu, hJu⟩
      rcases hK with ⟨v, hv, hzv, hKv⟩
      refine ⟨u + v, hu.add hv, ?_, ?_⟩
      · intro x hx
        change u x + v x = 0
        rw [hzu hx, hzv hx]
        simp
      · intro j x
        change J j x + K j x =
          iteratedFDerivWithin ℝ j.val (u + v) (closure Ω) x
        rw [hJu j x, hKv j x]
        symm
        exact iteratedFDerivWithin_add_apply
          ((hu x x.property).of_le
            (by exact_mod_cast (show j.val ≤ 2 by omega)))
          ((hv x x.property).of_le
            (by exact_mod_cast (show j.val ≤ 2 by omega)))
          hUD x.property
    smul_mem' := by
      intro t J hJ
      rcases hJ with ⟨u, hu, hzu, hJu⟩
      refine ⟨t • u, hu.const_smul t, ?_, ?_⟩
      · intro x hx
        change t • u x = 0
        rw [hzu hx]
        simp
      · intro j x
        change t • J j x =
          iteratedFDerivWithin ℝ j.val (t • u) (closure Ω) x
        rw [hJu j x]
        symm
        exact iteratedFDerivWithin_const_smul_apply
          ((hu x x.property).of_le
            (by exact_mod_cast (show j.val ≤ 2 by omega)))
          hUD x.property }

abbrev C2ZeroHolderSpace (α : ℝ≥0) (Ω : Set E)
    (hUD : UniqueDiffOn ℝ (closure Ω)) :=
  ↥(c2ZeroJetSubmodule α Ω hUD)

variable {α : ℝ≥0} {Ω : Set E}
variable (hUD : UniqueDiffOn ℝ (closure Ω))

def c2ZeroHolderRepresentative
    (J : C2ZeroHolderSpace α Ω hUD) : E → ℝ :=
  Classical.choose J.property

theorem c2ZeroHolderRepresentative_spec
    (J : C2ZeroHolderSpace α Ω hUD) :
    ContDiffOn ℝ 2 (c2ZeroHolderRepresentative hUD J) (closure Ω) ∧
    EqOn (c2ZeroHolderRepresentative hUD J) (fun _ => 0) (frontier Ω) ∧
    ∀ (j : Fin 3) (x : closure Ω),
      J.val j x =
        iteratedFDerivWithin ℝ j.val
          (c2ZeroHolderRepresentative hUD J) (closure Ω) x :=
  Classical.choose_spec J.property

def c2ZeroHolderJetCLM (j : Fin 3) :
    C2ZeroHolderSpace α Ω hUD →L[ℝ]
      BoundedHolderSpace (X := closure Ω)
        (F := ContinuousMultilinearMap ℝ (fun _ : Fin j.val => E) ℝ) α :=
  ({ toFun := fun J => J.val j
     map_add' := by
       intro J K
       rfl
     map_smul' := by
       intro t J
       rfl } :
    C2ZeroHolderSpace α Ω hUD →ₗ[ℝ]
      BoundedHolderSpace (X := closure Ω)
        (F := ContinuousMultilinearMap ℝ (fun _ : Fin j.val => E) ℝ) α
  ).mkContinuous 1 (by
    intro J
    change ‖J.val j‖ ≤ 1 * ‖J.val‖
    simpa only [one_mul] using (norm_le_pi_norm J.val j))

@[simp]
theorem c2ZeroHolderJetCLM_apply
    (j : Fin 3) (J : C2ZeroHolderSpace α Ω hUD) (x : closure Ω) :
    c2ZeroHolderJetCLM hUD j J x = J.val j x :=
  rfl

def c2ZeroHolderValueCLM :
    C2ZeroHolderSpace α Ω hUD →L[ℝ]
      BoundedHolderSpace (X := closure Ω) (F := ℝ) α :=
  (holderPostcomposition
    (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  ).comp (c2ZeroHolderJetCLM hUD 0)

theorem c2ZeroHolderValueCLM_eq_representative
    (J : C2ZeroHolderSpace α Ω hUD) (x : closure Ω) :
    c2ZeroHolderValueCLM hUD J x = c2ZeroHolderRepresentative hUD J x := by
  change (continuousMultilinearCurryFin0 ℝ E ℝ)
    (J.val (0 : Fin 3) x) = c2ZeroHolderRepresentative hUD J x
  rw [(c2ZeroHolderRepresentative_spec hUD J).2.2 (0 : Fin 3) x]
  change (continuousMultilinearCurryFin0 ℝ E ℝ)
    (iteratedFDerivWithin ℝ 0
      (c2ZeroHolderRepresentative hUD J) (closure Ω) x) =
    c2ZeroHolderRepresentative hUD J x
  rw [iteratedFDerivWithin_zero_eq_comp]
  exact (continuousMultilinearCurryFin0 ℝ E ℝ).apply_symm_apply
    (c2ZeroHolderRepresentative hUD J x)

theorem c2ZeroHolder_value_ext
    {J K : C2ZeroHolderSpace α Ω hUD}
    (heq : ∀ x : closure Ω,
      c2ZeroHolderValueCLM hUD J x = c2ZeroHolderValueCLM hUD K x) :
    J = K := by
  have hrep :
      EqOn (c2ZeroHolderRepresentative hUD J)
        (c2ZeroHolderRepresentative hUD K) (closure Ω) := by
    intro x hx
    exact
      (c2ZeroHolderValueCLM_eq_representative hUD J ⟨x, hx⟩).symm.trans
        ((heq ⟨x, hx⟩).trans
          (c2ZeroHolderValueCLM_eq_representative hUD K ⟨x, hx⟩))
  apply Subtype.ext
  funext j
  apply boundedHolderSpace_ext
  intro x
  rw [(c2ZeroHolderRepresentative_spec hUD J).2.2 j x,
    (c2ZeroHolderRepresentative_spec hUD K).2.2 j x]
  exact iteratedFDerivWithin_congr hrep x.property j.val

def c2ZeroHolderOfActualBound
    {u : E → ℝ} {A : ℝ}
    (hA : 0 ≤ A)
    (hu : ActualC2HolderBound (α : ℝ) (closure Ω) u A)
    (hz : EqOn u (fun _ => 0) (frontier Ω)) :
    C2ZeroHolderSpace α Ω hUD :=
  ⟨(fun j =>
      ⟨fun x => iteratedFDerivWithin ℝ j.val u (closure Ω) x,
        actualC2HolderBound_jet_isBoundedHolder hUD hA hu (by omega)⟩),
    ⟨u, hu.1, hz, by
      intro j x
      rfl⟩⟩

@[simp]
theorem c2ZeroHolderOfActualBound_jet
    {u : E → ℝ} {A : ℝ}
    (hA : 0 ≤ A)
    (hu : ActualC2HolderBound (α : ℝ) (closure Ω) u A)
    (hz : EqOn u (fun _ => 0) (frontier Ω))
    (j : Fin 3) (x : closure Ω) :
    (c2ZeroHolderOfActualBound hUD hA hu hz).val j x =
      iteratedFDerivWithin ℝ j.val u (closure Ω) x :=
  rfl

theorem c2ZeroHolderOfActualBound_value
    {u : E → ℝ} {A : ℝ}
    (hA : 0 ≤ A)
    (hu : ActualC2HolderBound (α : ℝ) (closure Ω) u A)
    (hz : EqOn u (fun _ => 0) (frontier Ω))
    (x : closure Ω) :
    c2ZeroHolderValueCLM hUD (c2ZeroHolderOfActualBound hUD hA hu hz) x =
      u x := by
  change (continuousMultilinearCurryFin0 ℝ E ℝ)
    (iteratedFDerivWithin ℝ 0 u (closure Ω) x) = u x
  rw [iteratedFDerivWithin_zero_eq_comp]
  exact (continuousMultilinearCurryFin0 ℝ E ℝ).apply_symm_apply (u x)

end RadialPower.SharpSchauder
