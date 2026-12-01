import ProjectionActualHolderJets

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Set
namespace RadialPower.ProjectionBoundaryRegularity
open ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform actual C2 Holder composition. Every input concerning the inner
map refers to its genuine ordinary derivatives. Constants precede the outer
function and its bound. -/
theorem actual_C2_holder_comp_of_bounds {S T : Set E}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {g : E → E} (hg : ContDiff ℝ 2 g) (hmap : MapsTo g S T)
    {α D H J : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hgb : ∀ x ∈ S,‖fderiv ℝ g x‖ ≤ D ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ D)
    (hgh : ∀ x ∈ S,∀ y ∈ S,
      ‖fderiv ℝ g x-fderiv ℝ g y‖ ≤ J*dist x y^α ∧
      ‖iteratedFDeriv ℝ 2 g x-iteratedFDeriv ℝ 2 g y‖ ≤ J*dist x y^α)
    (hgdist : ∀ x ∈ S,∀ y ∈ S,dist (g x) (g y)^α ≤ H*dist x y^α) :
    ∃ C : ℝ,0 < C ∧ ∀ (v : E → ℝ) (A : ℝ),0 ≤ A → ActualC2HolderBound α T v A →
      ActualC2HolderBound α S (v ∘ g) (C*A) := by
  let C : ℝ := 1+2*D+4*(D+D^2)+H+2*(H*D+J)+4*(H*D+J+H*D^2+2*D*J)
  have hC : 0 < C := by dsimp [C]; positivity
  have h1C : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg D,mul_nonneg hH hD,mul_nonneg hD hJ,mul_nonneg hH (sq_nonneg D)]
  have h2C : 2*D ≤ C := by dsimp [C]; nlinarith [sq_nonneg D,mul_nonneg hH hD,mul_nonneg hD hJ,mul_nonneg hH (sq_nonneg D)]
  have hBC : 4*(D+D^2) ≤ C := by dsimp [C]; nlinarith [mul_nonneg hH hD,mul_nonneg hD hJ,mul_nonneg hH (sq_nonneg D)]
  have hHC : H ≤ C := by dsimp [C]; nlinarith [sq_nonneg D,mul_nonneg hH hD,mul_nonneg hD hJ,mul_nonneg hH (sq_nonneg D)]
  have hGC : 2*(H*D+J) ≤ C := by dsimp [C]; nlinarith [sq_nonneg D,mul_nonneg hH hD,mul_nonneg hD hJ,mul_nonneg hH (sq_nonneg D)]
  have hHHC : 4*(H*D+J+H*D^2+2*D*J) ≤ C := by dsimp [C]; nlinarith [sq_nonneg D,mul_nonneg hH hD]
  refine ⟨C,hC,?_⟩
  intro v A hA hv
  obtain ⟨hreg,hfirst,hsecond⟩ := within_composition_two_formulas hS hT hg hmap hv.1
  have hAp (x : E) (hx : x ∈ S) := hv.2.1 (g x) (hmap hx)
  have hAB (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) :
      ‖fderivWithin ℝ v T (g x)-fderivWithin ℝ v T (g y)‖ ≤ A*H*dist x y^α ∧
      ‖iteratedFDerivWithin ℝ 2 v T (g x)-iteratedFDerivWithin ℝ 2 v T (g y)‖ ≤ A*H*dist x y^α := by
    have hh := hv.2.2 (g x) (hmap hx) (g y) (hmap hy)
    have hp := mul_le_mul_of_nonneg_left (hgdist x hx y hy) hA
    simpa only [mul_assoc] using And.intro (hh.2.1.trans hp) (hh.2.2.trans hp)
  have heval (x : E) (hx : x ∈ S) (i : Fin 2) :
      ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ ≤ D := by
    exact (by simpa using (fderiv ℝ g x).le_opNorm (EuclideanSpace.single i 1) :
      ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ g x‖).trans (hgb x hx).1
  have hevaldiff (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) (i : Fin 2) :
      ‖fderiv ℝ g x (EuclideanSpace.single i 1)-fderiv ℝ g y (EuclideanSpace.single i 1)‖ ≤ J*dist x y^α := by
    have he := (fderiv ℝ g x-fderiv ℝ g y).le_opNorm (EuclideanSpace.single i 1)
    have he' : ‖fderiv ℝ g x (EuclideanSpace.single i 1)-fderiv ℝ g y (EuclideanSpace.single i 1)‖ ≤
        ‖fderiv ℝ g x-fderiv ℝ g y‖ := by simpa using he
    exact he'.trans (hgh x hx y hy).1
  refine ⟨hreg,?_,?_⟩
  · intro x hx
    refine ⟨(hAp x hx).1.trans (by nlinarith),?_,?_⟩
    · have hc : ‖fderivWithin ℝ (v ∘ g) S x‖ ≤ 2*(A*D) := by
        apply plane_linear_norm_le_coordinate_bound _ (mul_nonneg hA hD)
        intro i
        rw [hfirst x hx,ContinuousLinearMap.comp_apply]
        exact ((fderivWithin ℝ v T (g x)).le_opNorm _).trans
          (mul_le_mul (hAp x hx).2.1 (heval x hx i) (norm_nonneg _) hA)
      nlinarith [mul_le_mul_of_nonneg_right h2C hA]
    · have hc : ‖iteratedFDerivWithin ℝ 2 (v ∘ g) S x‖ ≤ 4*(A*D+A*D^2) := by
        apply plane_multilinear_two_norm_le_coordinate_bound _ (by positivity)
        intro i j
        rw [hsecond x hx]
        apply (norm_add_le _ _).trans
        have hi := (norm_two_plane_basis_le (iteratedFDeriv ℝ 2 g x) i j).trans (hgb x hx).2
        have hb := (iteratedFDerivWithin ℝ 2 v T (g x)).le_opNorm_mul_pow_of_le
          ((norm_two_plane_images_le (fderiv ℝ g x) i j).trans (hgb x hx).1)
        exact add_le_add
          (((fderivWithin ℝ v T (g x)).le_opNorm _).trans (mul_le_mul (hAp x hx).2.1 hi (norm_nonneg _) hA))
          (hb.trans (mul_le_mul_of_nonneg_right (hAp x hx).2.2 (sq_nonneg D)))
      nlinarith [mul_le_mul_of_nonneg_right hBC hA]
  · intro x hx y hy
    let t : ℝ := dist x y^α
    have ht : 0 ≤ t := Real.rpow_nonneg dist_nonneg _
    have hdt := hAB x hx y hy
    refine ⟨?_,?_,?_⟩
    · have hh := (hv.2.2 (g x) (hmap hx) (g y) (hmap hy)).1
      have hp := mul_le_mul_of_nonneg_left (hgdist x hx y hy) hA
      change ‖v (g x)-v (g y)‖ ≤ C*A*t
      exact (hh.trans hp).trans (by nlinarith [mul_le_mul_of_nonneg_right hHC (mul_nonneg hA ht)])
    · have hc : ‖fderivWithin ℝ (v ∘ g) S x-fderivWithin ℝ (v ∘ g) S y‖ ≤ 2*(A*H*t*D+A*(J*t)) := by
        apply plane_linear_norm_le_coordinate_bound _ (by positivity)
        intro i
        simp only [sub_apply,hfirst x hx,hfirst y hy,ContinuousLinearMap.comp_apply]
        exact linear_mixed_difference_le _ _ _ _ (hAp y hy).2.1 hdt.1 (heval x hx i) (hevaldiff x hx y hy i)
      change ‖fderivWithin ℝ (v ∘ g) S x-fderivWithin ℝ (v ∘ g) S y‖ ≤ C*A*t
      nlinarith [mul_le_mul_of_nonneg_right hGC (mul_nonneg hA ht)]
    · have hc : ‖iteratedFDerivWithin ℝ 2 (v ∘ g) S x-iteratedFDerivWithin ℝ 2 (v ∘ g) S y‖ ≤
          4*(A*H*t*D+A*(J*t)+(A*H*t*D^2+2*A*D*(J*t))) := by
        apply plane_multilinear_two_norm_le_coordinate_bound _ (by positivity)
        intro i j
        simp only [sub_apply,hsecond x hx,hsecond y hy]
        let b : Fin 2 → E := ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]
        have hi := (norm_two_plane_basis_le (iteratedFDeriv ℝ 2 g x) i j).trans (hgb x hx).2
        have hid : ‖iteratedFDeriv ℝ 2 g x b-iteratedFDeriv ℝ 2 g y b‖ ≤ J*t := by
          exact (norm_two_plane_basis_le (iteratedFDeriv ℝ 2 g x-iteratedFDeriv ℝ 2 g y) i j).trans (hgh x hx y hy).2
        have hl := linear_mixed_difference_le _ _ _ _ (hAp y hy).2.1 hdt.1 hi hid
        have hb := multilinear_two_mixed_difference_le
          (iteratedFDerivWithin ℝ 2 v T (g x)) (iteratedFDerivWithin ℝ 2 v T (g y)) _ _
          (hAp y hy).2.2 hdt.2
          ((norm_two_plane_images_le (fderiv ℝ g x) i j).trans (hgb x hx).1)
          ((norm_two_plane_images_le (fderiv ℝ g y) i j).trans (hgb y hy).1)
          ((norm_two_plane_images_sub_le (fderiv ℝ g x) (fderiv ℝ g y) i j).trans (hgh x hx y hy).1)
        have he : ∀ a b c d : ℝ,(a+b)-(c+d)=(a-c)+(b-d) := by intros; ring
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add hl hb)
      change ‖iteratedFDerivWithin ℝ 2 (v ∘ g) S x-iteratedFDerivWithin ℝ 2 (v ∘ g) S y‖ ≤ C*A*t
      nlinarith [mul_le_mul_of_nonneg_right hHHC (mul_nonneg hA ht)]

end RadialPower.ProjectionBoundaryRegularity
