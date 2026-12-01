import PaperGroundStateSchurFactor

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set
namespace PlanarArxiv.GroundStateIndex
open PaperRelativeIndex ProjectedSchur

variable {Y W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The bounded crossed pair has precisely the negative dimensions of
I minus B*B. All eliminations involve a positive identity block. -/
theorem crossed_pair_negativeDimensions (B : W →L[ℝ] Y) :
    negativeDimensions (fun z:Y×W=>‖z.1‖^2+‖z.2‖^2-2*inner ℝ (B z.2) z.1)=
      negativeDimensions (fun y:W=>‖y‖^2-‖B y‖^2) := by
  let Q : Y×W→ℝ := fun z=>‖z.1‖^2+‖z.2‖^2-2*inner ℝ (B z.2) z.1
  have he := negativeDimensions_equiv (LinearEquiv.prodComm ℝ W Y) Q (by simp [Q])
  rw [←he]
  apply negativeDimensions_positive_block _ (fun x:Y=>‖x‖^2) (-B.toLinearMap)
  · simp
  · simp
  · intro x;exact sq_nonneg _
  · rintro ⟨y,x⟩
    change ‖x‖^2+‖y‖^2-2*inner ℝ (B y) x=
      (‖y‖^2-‖B y‖^2)+‖x+-B y‖^2
    rw [←sub_eq_add_neg,norm_sub_sq_real,real_inner_comm x (B y)]
    ring

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The Schur index-one conclusion from the actual factor identities and
a codimension-one norm bound. This algebraic bridge also allows a kernel. -/
theorem schur_index_one_of_factors
    (U V : H →L[ℝ] X)
    (hC : U.adjoint.comp U=V.adjoint.comp V)
    (hD : U.adjoint.comp V=V.adjoint.comp U)
    (eX : (Y×W)≃ₗ[ℝ]X) (B : W →L[ℝ] Y)
    (haux : ∀z:Y×W,‖eX z‖^2+‖U.adjoint (eX z)‖^2-‖V.adjoint (eX z)‖^2=
      ‖z.1‖^2+‖z.2‖^2-2*inner ℝ (B z.2) z.1)
    (e : W) (hexpand : ‖e‖<‖B e‖)
    (hcontract : ∀x,inner ℝ e x=0 → ‖B x‖≤‖x‖) :
    IsGreatest (negativeDimensions (fun s=>inner ℝ
      (schur (U.adjoint.comp U) (U.adjoint.comp V) s) s)) 1 := by
  rw [schur_factor_negativeDimensions U V hC hD]
  have he := negativeDimensions_equiv eX
    (fun x=>‖x‖^2+‖U.adjoint x‖^2-‖V.adjoint x‖^2) (by simp)
  rw [←he]
  change IsGreatest (negativeDimensions (fun z:Y×W=>‖eX z‖^2+‖U.adjoint (eX z)‖^2-‖V.adjoint (eX z)‖^2)) 1
  simp_rw [haux]
  rw [crossed_pair_negativeDimensions]
  exact contraction_hyperplane_negative_index_one B e hexpand hcontract

end PlanarArxiv.GroundStateIndex
