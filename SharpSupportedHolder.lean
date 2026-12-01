import DifferentialGeometry.Analysis.Schauder.Holder.CompleteSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Analysis.Schauder

namespace RadialPower.SharpSchauder

variable {X : Type*} [MetricSpace X]

def supportedHolderSubmodule (alpha : NNReal) (S : Set X) :
    Submodule ℝ (BoundedHolderSpace (X := X) (F := ℝ) alpha) where
  carrier := {f | ∀ x, x ∉ S → f x = 0}
  zero_mem' := by
    intro x _
    rfl
  add_mem' := by
    intro f g hf hg x hx
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c • f x = 0
    rw [hf x hx, smul_zero]

@[simp]
theorem mem_supportedHolderSubmodule {alpha : NNReal} {S : Set X}
    {f : BoundedHolderSpace (X := X) (F := ℝ) alpha} :
    f ∈ supportedHolderSubmodule alpha S ↔
      ∀ x, x ∉ S → f x = 0 :=
  Iff.rfl

def boundedHolderEvaluation (alpha : NNReal) (x : X) :
    BoundedHolderSpace (X := X) (F := ℝ) alpha →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (by
      intro f
      change ‖f x‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using norm_boundedHolderSpace_apply_le f x)

@[simp]
theorem boundedHolderEvaluation_apply (alpha : NNReal) (x : X)
    (f : BoundedHolderSpace (X := X) (F := ℝ) alpha) :
    boundedHolderEvaluation alpha x f = f x :=
  rfl

theorem isClosed_supportedHolderSubmodule (alpha : NNReal) (S : Set X) :
    IsClosed
      (supportedHolderSubmodule alpha S :
        Set (BoundedHolderSpace (X := X) (F := ℝ) alpha)) := by
  have heq :
      (supportedHolderSubmodule alpha S :
        Set (BoundedHolderSpace (X := X) (F := ℝ) alpha)) =
      ⋂ x : X, ⋂ (_ : x ∉ S),
        (boundedHolderEvaluation alpha x) ⁻¹' ({0} : Set ℝ) := by
    ext f
    change (∀ x, x ∉ S → f x = 0) ↔
      f ∈ ⋂ x : X, ⋂ (_ : x ∉ S),
        (boundedHolderEvaluation alpha x) ⁻¹' ({0} : Set ℝ)
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      boundedHolderEvaluation_apply]
  rw [heq]
  exact isClosed_iInter fun x =>
    isClosed_iInter fun _ =>
      isClosed_singleton.preimage (boundedHolderEvaluation alpha x).continuous

instance supportedHolderCompleteSpace (alpha : NNReal) (S : Set X) :
    CompleteSpace (supportedHolderSubmodule (X := X) alpha S) :=
  (isClosed_supportedHolderSubmodule alpha S).completeSpace_coe

theorem supportedHolder_support_subset {alpha : NNReal} {S : Set X}
    (f : supportedHolderSubmodule (X := X) alpha S) :
    Function.support
      (fun x => (f.1 : BoundedHolderSpace (X := X) (F := ℝ) alpha) x) ⊆ S := by
  intro x hx
  by_contra h
  exact hx (f.2 x h)

theorem supportedHolder_hasCompactSupport {alpha : NNReal} {S : Set X}
    (hS : IsCompact S)
    (f : supportedHolderSubmodule (X := X) alpha S) :
    HasCompactSupport
      (fun x => (f.1 : BoundedHolderSpace (X := X) (F := ℝ) alpha) x) := by
  change IsCompact
    (closure (Function.support
      (fun x => (f.1 : BoundedHolderSpace (X := X) (F := ℝ) alpha) x)))
  exact hS.of_isClosed_subset isClosed_closure
    (closure_minimal (supportedHolder_support_subset f) hS.isClosed)

theorem norm_supportedHolder_apply_le {alpha : NNReal} {S : Set X}
    (f : supportedHolderSubmodule (X := X) alpha S) (x : X) :
    ‖(f.1 : BoundedHolderSpace (X := X) (F := ℝ) alpha) x‖ ≤ ‖f‖ := by
  exact norm_boundedHolderSpace_apply_le f.1 x

theorem supportedHolder_holderWith {alpha : NNReal} {S : Set X}
    (f : supportedHolderSubmodule (X := X) alpha S) :
    HolderWith ‖f‖₊ alpha
      (fun x => (f.1 : BoundedHolderSpace (X := X) (F := ℝ) alpha) x) := by
  exact boundedHolderSpace_holderWith f.1

end RadialPower.SharpSchauder
