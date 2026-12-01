import SharpHolderAugmentedForward
import SharpC2ZeroHolderOperations

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set
open scoped Topology NNReal BoundedContinuousFunction ContDiff

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis.Schauder ProjectedLinear ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_holder_lifted_inverse
    {Ω : Set E} {α : ℝ≥0} (hUD : UniqueDiffOn ℝ (closure Ω))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι]
    (T : X →L[ℝ] (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ)))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAu : ∀ x : X,
      ActualC2HolderBound (α : ℝ) (closure Ω)
        (closedDatumExtension (T x).1.1) (A * ‖x‖))
    (hBv : ∀ x : X,
      ActualC2HolderBound (α : ℝ) (closure Ω)
        (closedDatumExtension (T x).1.2) (B * ‖x‖))
    (hzu : ∀ x : X,
      EqOn (closedDatumExtension (T x).1.1) (fun _ => 0) (frontier Ω))
    (hzv : ∀ x : X,
      EqOn (closedDatumExtension (T x).1.2) (fun _ => 0) (frontier Ω)) :
    ∃ L : X →L[ℝ] AugmentedC2ZeroHolder Ω α hUD ι,
      ∀ x : X,
        (∀ y : closure Ω,
          c2ZeroHolderValueCLM hUD (L x).1.1 y = (T x).1.1 y ∧
          c2ZeroHolderValueCLM hUD (L x).1.2 y = (T x).1.2 y) ∧
        (L x).2 = (T x).2 := by
  let u : X → E → ℝ := fun x => closedDatumExtension (T x).1.1
  let v : X → E → ℝ := fun x => closedDatumExtension (T x).1.2
  have haddu (f g : X) :
      EqOn (u (f + g)) (u f + u g) (closure Ω) := by
    intro x hx
    simp only [u, closedDatumExtension_apply _ x hx, T.map_add,
      Prod.fst_add, Pi.add_apply, BoundedContinuousFunction.add_apply]
  have haddv (f g : X) :
      EqOn (v (f + g)) (v f + v g) (closure Ω) := by
    intro x hx
    simp only [v, closedDatumExtension_apply _ x hx, T.map_add,
      Prod.fst_add, Prod.snd_add, Pi.add_apply,
      BoundedContinuousFunction.add_apply]
  have hsmulu (t : ℝ) (f : X) :
      EqOn (u (t • f)) (t • u f) (closure Ω) := by
    intro x hx
    simp only [u, closedDatumExtension_apply _ x hx, T.map_smul,
      Pi.smul_apply]
    rfl
  have hsmulv (t : ℝ) (f : X) :
      EqOn (v (t • f)) (t • v f) (closure Ω) := by
    intro x hx
    simp only [v, closedDatumExtension_apply _ x hx, T.map_smul,
      Pi.smul_apply]
    rfl
  let U := c2ZeroHolderFamilyCLM hUD u haddu hsmulu hA hAu hzu
  let V := c2ZeroHolderFamilyCLM hUD v haddv hsmulv hB hBv hzv
  let C : X →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp T
  let L : X →L[ℝ] AugmentedC2ZeroHolder Ω α hUD ι :=
    (U.prod V).prod C
  refine ⟨L, ?_⟩
  intro x
  refine ⟨?_, rfl⟩
  intro y
  constructor
  · change
      c2ZeroHolderValueCLM hUD
        (c2ZeroHolderFamilyCLM hUD u haddu hsmulu hA hAu hzu x) y =
      (T x).1.1 y
    rw [c2ZeroHolderFamilyCLM_value]
    exact closedDatumExtension_apply _ y y.property
  · change
      c2ZeroHolderValueCLM hUD
        (c2ZeroHolderFamilyCLM hUD v haddv hsmulv hB hBv hzv x) y =
      (T x).1.2 y
    rw [c2ZeroHolderFamilyCLM_value]
    exact closedDatumExtension_apply _ y y.property

end RadialPower.SharpSchauder
