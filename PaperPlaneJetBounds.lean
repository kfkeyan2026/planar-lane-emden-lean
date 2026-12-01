import PaperOAINormalJet

/-! Quantitative planar normal-jet lifting for a nonzero Laplacian trace. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Metric InnerProductSpace Laplacian

namespace PlanarArxiv.OAIBoundary

open OAI.Analysis.Normed.Function.Holder

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem laplacian_coordinate {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian f : EuclideanSpace ℝ (Fin m) → ℝ) x =
      ∑ i : Fin m, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin m) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  simp only [EuclideanSpace.basisFun_apply]
  rfl

private def planarTrace (A : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin 2, A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))

private theorem norm_planarTrace_le (A : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖planarTrace A‖ ≤ 2 * ‖A‖ := by
  have hdiag (i : Fin 2) :
      ‖A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖A‖ := by
    let e : E := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e]
    change ‖A e e‖ ≤ ‖A‖
    calc
      ‖A e e‖ ≤ ‖A e‖ * ‖e‖ := (A e).le_opNorm e
      _ = ‖A e‖ := by rw [he, mul_one]
      _ ≤ ‖A‖ * ‖e‖ := A.le_opNorm e
      _ = ‖A‖ := by rw [he, mul_one]
  unfold planarTrace
  rw [Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (hdiag 0) (hdiag 1)).trans_eq (two_mul ‖A‖).symm)

private theorem planarTrace_sub (A B : E →L[ℝ] E →L[ℝ] ℝ) :
    planarTrace (A - B) = planarTrace A - planarTrace B := by
  simp only [planarTrace, sub_apply, Finset.sum_sub_distrib]

/-- A compactly supported normal second-jet lift with uniform bounds on the
value, genuine derivatives, and Laplacian. -/
theorem planar_boundary_laplacian_lift_bounds {α R : ℝ}
    (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → ℝ), Continuous f → ∀ H : ℝ, 0 ≤ H →
      (∀ x, R < ‖x‖ → f x = 0) →
      (∀ x, 0 ≤ x 1 → ∀ y, 0 ≤ y 1 → |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      ∃ W : E → ℝ, ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, 2 * R ≤ ‖x‖ → W x = 0) ∧
        (∀ x, x 1 = 0 → W x = 0) ∧
        (∀ x, x 1 = 0 → fderiv ℝ W x = 0) ∧
        (∀ x, x 1 = 0 → laplacian W x = f x) ∧
        (∀ x, |W x| ≤ C * H) ∧
        (∀ x, ‖fderiv ℝ W x‖ ≤ C * H) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ C * H) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C * H) * ‖x - y‖ ^ α) ∧
        (∀ x, |laplacian W x| ≤ 2 * C * H) ∧
        (∀ x y, |laplacian W x - laplacian W y| ≤ (2 * C * H) * ‖x - y‖ ^ α) := by
  obtain ⟨C₀, hC₀, hlift⟩ :=
    OAI.Analysis.PDE.Schauder.exists_boundary_jet_lift (1 : Fin 2) hα hαone hR
  let B : ℝ := 1 + (2 * R + 1) ^ α
  have hB : 0 < B := by
    dsimp [B]
    positivity
  let C : ℝ := C₀ * B
  refine ⟨C, mul_pos hC₀ hB, ?_⟩
  intro f hf H hH hs hh
  let e : E := EuclideanSpace.single 1 1
  have he : ‖e‖ = 1 := by simp [e]
  have hcoord (x : E) : inner ℝ e x = x 1 := by
    simp [e, EuclideanSpace.inner_single_left]
  obtain ⟨F, hF, hsF, hnF⟩ :=
    OAI.Analysis.PDE.Schauder.exists_halfspace_holder_extension e he f hf hR.le hα.le hH hs
      (by simpa only [hcoord] using hh)
  obtain ⟨U, hnU, hc, hsU, hz, hfirst, _, hlap⟩ := hlift F hsF
  have hnorm : ‖U‖ ≤ C * H := by
    calc
      ‖U‖ ≤ C₀ * ‖F‖ := hnU
      _ ≤ C₀ * (B * H) := mul_le_mul_of_nonneg_left hnF hC₀.le
      _ = C * H := by dsimp [C]; ring
  let W : E → ℝ := fullValue U
  have hsecond (x : E) : ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ C * H :=
    (fullValue_second_norm_le U x).trans hnorm
  have hholder (x y : E) :
      ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
        (C * H) * ‖x - y‖ ^ α := by
    apply (fullValue_second_holder U x y).trans
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (norm_nonneg _) _)
  have htrace (x : E) :
      laplacian W x = planarTrace (fderiv ℝ (fderiv ℝ W) x) :=
    laplacian_coordinate W x
  refine ⟨W, contDiff_fullValue U, hc, hsU, hz, hfirst, ?_, ?_, ?_,
    hsecond, hholder, ?_, ?_⟩
  · intro x hx
    change laplacian (fullValue U) x = f x
    rw [hlap x hx, hF x (by rw [hcoord, hx])]
  · intro x
    rw [← Real.norm_eq_abs]
    exact (fullValue_norm_le U x).trans hnorm
  · intro x
    exact (fullValue_first_norm_le U x).trans hnorm
  · intro x
    rw [← Real.norm_eq_abs, htrace x]
    calc
      ‖planarTrace (fderiv ℝ (fderiv ℝ W) x)‖ ≤
          2 * ‖fderiv ℝ (fderiv ℝ W) x‖ := norm_planarTrace_le _
      _ ≤ 2 * (C * H) := mul_le_mul_of_nonneg_left (hsecond x) (by norm_num)
      _ = 2 * C * H := by dsimp [C]; ring
  · intro x y
    rw [← Real.norm_eq_abs, htrace x, htrace y, ← planarTrace_sub]
    calc
      ‖planarTrace (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y)‖ ≤
          2 * ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ :=
        norm_planarTrace_le _
      _ ≤ 2 * ((C * H) * ‖x - y‖ ^ α) :=
        mul_le_mul_of_nonneg_left (hholder x y) (by norm_num)
      _ = (2 * C * H) * ‖x - y‖ ^ α := by simp only [mul_assoc]

end PlanarArxiv.OAIBoundary
