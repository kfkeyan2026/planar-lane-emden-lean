import PaperGroundStatePositiveBlock
import PaperHessianRotation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set
namespace PlanarArxiv.GroundStateIndex
open PaperRelativeIndex
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The two positive-block eliminations identify the negative dimensions
of a Schur form and its auxiliary-space form. No invertibility of either
remaining form, spectral splitting or finite negative index is assumed. -/
theorem negativeDimensions_schur_auxiliary
    (V : H →L[ℝ] X) (G : X →L[ℝ] X) (Z : H →L[ℝ] X)
    (hG : ∀x,0 ≤ inner ℝ (G x) x)
    (hGs : ∀x y,inner ℝ (G x) y=inner ℝ x (G y))
    (hZ : ∀s,G (Z s)=V s) :
    negativeDimensions (fun s=>‖s‖^2-inner ℝ (V s) (Z s))=
      negativeDimensions (fun x=>inner ℝ (G x) x-‖V.adjoint x‖^2) := by
  let Q : H × X → ℝ := fun z=>‖z.1‖^2+2*inner ℝ (V z.1) z.2+inner ℝ (G z.2) z.2
  have hfirst : negativeDimensions Q=
      negativeDimensions (fun s=>‖s‖^2-inner ℝ (V s) (Z s)) := by
    apply negativeDimensions_positive_block _ (fun x=>inner ℝ (G x) x) Z.toLinearMap Q
    · simp
    · simp
    · exact hG
    · rintro ⟨s,x⟩
      change ‖s‖^2+2*inner ℝ (V s) x+inner ℝ (G x) x=
        (‖s‖^2-inner ℝ (V s) (Z s))+inner ℝ (G (x+Z s)) (x+Z s)
      have hcross : inner ℝ (G x) (Z s)=inner ℝ (V s) x := by
        rw [hGs x (Z s),hZ,real_inner_comm x (V s)]
      simp only [map_add,inner_add_left,inner_add_right,hZ,hcross]
      ring
  let R : X × H → ℝ := fun z=>Q (z.2,z.1)
  have hsecond : negativeDimensions R=
      negativeDimensions (fun x=>inner ℝ (G x) x-‖V.adjoint x‖^2) := by
    apply negativeDimensions_positive_block _ (fun s:H=>‖s‖^2) V.adjoint.toLinearMap R
    · simp
    · simp
    · intro s;exact sq_nonneg _
    · rintro ⟨x,s⟩
      change ‖s‖^2+2*inner ℝ (V s) x+inner ℝ (G x) x=
        (inner ℝ (G x) x-‖V.adjoint x‖^2)+‖s+V.adjoint x‖^2
      rw [norm_add_sq_real,ContinuousLinearMap.adjoint_inner_right]
      ring
  have he : negativeDimensions R=negativeDimensions Q :=
    ProjectedSchur.negativeDimensions_equiv (LinearEquiv.prodComm ℝ X H) Q (by simp [Q])
  exact hfirst.symm.trans (he.symm.trans hsecond)

end PlanarArxiv.GroundStateIndex
