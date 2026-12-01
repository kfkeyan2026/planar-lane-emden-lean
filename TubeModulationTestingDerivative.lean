import TransportTestingJointC1
import TransportCoordinateIdentification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Matching

open ReducedEquations ProjectedLinear

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem testing_weight_fixed_point_hasDerivAt
    {L : ℝ → ℝ} {ξ : ℝ → E} {a t₀ : ℝ} {w : E}
    (hL : HasDerivAt L a t₀) (hξ : HasDerivAt ξ w t₀)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1) (j : Fin 2) (x : E) :
    HasDerivAt (fun t => translationTestingWeight χ (Real.exp (-L t)) (ξ t) j x)
      (a * scaledTestingDilation χ (Real.exp (-L t₀)) (ξ t₀) j x -
        fderiv ℝ (translationTestingWeight χ (Real.exp (-L t₀)) (ξ t₀) j) x w) t₀ := by
  let f : ℝ × E → ℝ := fun p =>
    translationTestingWeight χ (Real.exp (-p.1)) (ξ t₀) j p.2
  let p : ℝ × E := (L t₀, x)
  let D : (ℝ × E) →L[ℝ] ℝ := fderiv ℝ f p
  have hf : ContDiff ℝ 1 f := by
    have hcut : ContDiff ℝ 1 (fun y : E => χ ‖y‖) := by
      convert! radial_cutoff_contDiff (n := 1) hχ hnear (0 : E) using 1
      funext y
      simp only [sub_zero]
    have hker : ContDiff ℝ 1 (normalizedTranslationKernel j) :=
      (normalizedTranslationKernel_contDiff j).of_le (by simp)
    have hd : ContDiff ℝ 1 (fun q : ℝ × E => q.2 - ξ t₀) :=
      contDiff_snd.sub contDiff_const
    have he : ContDiff ℝ 1 (fun q : ℝ × E => Real.exp q.1) :=
      Real.contDiff_exp.comp contDiff_fst
    have hproduct : ContDiff ℝ 1
        (fun q : ℝ × E =>
          χ ‖q.2 - ξ t₀‖ * Real.exp q.1 ^ 2 *
            normalizedTranslationKernel j (Real.exp q.1 • (q.2 - ξ t₀))) :=
      ((hcut.comp hd).mul (he.pow 2)).mul (hker.comp (he.smul hd))
    convert! hproduct using 1
    funext q
    dsimp [f]
    rw [translationTestingWeight_eq_kernel, Real.exp_neg, inv_inv]
  have hfderiv : HasFDerivAt f D p :=
    ((hf.differentiable (by simp)) p).hasFDerivAt
  have hscale₁ :
      HasDerivAt
        (fun t => translationTestingWeight χ (Real.exp (-L t)) (ξ t₀) j x)
        (D (a, (0 : E))) t₀ := by
    have hh := hfderiv.comp_hasDerivAt_of_eq t₀
      (hL.prodMk (hasDerivAt_const t₀ x))
      (show (L t₀, x) = p from rfl)
    change HasDerivAt (fun t => f (L t, x)) (D (a, (0 : E))) t₀
    exact hh
  have hscale :
      D (a, (0 : E)) =
        a * scaledTestingDilation χ (Real.exp (-L t₀)) (ξ t₀) j x :=
    hscale₁.unique (logarithmic_testing_scale_hasDerivAt hL χ (ξ t₀) x j)
  let g : E → ℝ :=
    translationTestingWeight χ (Real.exp (-L t₀)) (ξ t₀) j
  have hg : ContDiff ℝ 1 g := by
    have hinner : ContDiff ℝ 1 (fun y : E => (L t₀, y)) :=
      contDiff_const.prodMk contDiff_id
    have hh := hf.comp hinner
    change ContDiff ℝ 1 (fun y : E => f (L t₀, y))
    exact hh
  have hy : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hspace₁ :
      HasDerivAt (fun t : ℝ => g (x + t • w)) (D (0, w)) 0 := by
    have hp :
        HasDerivAt (fun t : ℝ => (L t₀, x + t • w)) (0, w) 0 :=
      (hasDerivAt_const (0 : ℝ) (L t₀)).prodMk hy
    have hh := hfderiv.comp_hasDerivAt_of_eq 0 hp
      (show p = (L t₀, x + (0 : ℝ) • w) by
        simp only [zero_smul, add_zero, p])
    change HasDerivAt (fun t : ℝ => f (L t₀, x + t • w)) (D (0, w)) 0
    exact hh
  have hspace₂ :
      HasDerivAt (fun t : ℝ => g (x + t • w)) (fderiv ℝ g x w) 0 := by
    have hgderiv := (hg.differentiable (by simp) x).hasFDerivAt
    have hh := hgderiv.comp_hasDerivAt_of_eq 0 hy
      (show x = x + (0 : ℝ) • w by
        simp only [zero_smul, add_zero])
    exact hh
  have hspace : D (0, w) = fderiv ℝ g x w :=
    hspace₁.unique hspace₂
  have hvelocity :
      (a, -w) = (a, (0 : E)) - ((0 : ℝ), w) := by
    simp
  have hderivative :
      D (a, -w) =
        a * scaledTestingDilation χ (Real.exp (-L t₀)) (ξ t₀) j x -
          fderiv ℝ
            (translationTestingWeight χ (Real.exp (-L t₀)) (ξ t₀) j) x w := by
    rw [hvelocity, map_sub, hscale, hspace]
  have hrelative :
      HasDerivAt (fun t => x - ξ t + ξ t₀) (-w) t₀ := by
    simpa using ((hasDerivAt_const t₀ x).sub hξ).add_const (ξ t₀)
  have hactual :
      HasDerivAt (fun t => f (L t, x - ξ t + ξ t₀)) (D (a, -w)) t₀ := by
    have hinner :
        HasDerivAt (fun t : ℝ => (L t, x - ξ t + ξ t₀)) (a, -w) t₀ :=
      hL.prodMk hrelative
    have hh := hfderiv.comp_hasDerivAt_of_eq t₀ hinner
      (show p = (L t₀, x - ξ t₀ + ξ t₀) by
        simp only [sub_add_cancel, p])
    exact hh
  have heq :
      (fun t => f (L t, x - ξ t + ξ t₀)) =
        (fun t => translationTestingWeight χ (Real.exp (-L t)) (ξ t) j x) := by
    funext t
    dsimp [f]
    unfold translationTestingWeight
    have hsub : (x - ξ t + ξ t₀) - ξ t₀ = x - ξ t := by
      abel
    rw [hsub]
  rw [heq, hderivative] at hactual
  exact hactual

theorem testing_weight_coordinate_hasDerivAt {n : ℕ}
    {L : (Fin n → E) → ℝ} {L' : (Fin n → E) →L[ℝ] ℝ} {ξ : Fin n → E}
    (hL : HasFDerivAt L L' ξ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1)
    (i j : Fin n) (l h : Fin 2) (x : E) :
    HasDerivAt (fun t : ℝ => translationTestingWeight χ
      (Real.exp (-L (ξ+t • configurationCoordinateDirection i l)))
      ((ξ+t • configurationCoordinateDirection i l) j) h x)
      ((L' (configurationCoordinateDirection i l)) *
        scaledTestingDilation χ (Real.exp (-L ξ)) (ξ j) h x -
        (if i=j then coordinatePartial
          (translationTestingWeight χ (Real.exp (-L ξ)) (ξ j) h) l x else 0)) 0 := by
  classical
  let v : Fin n → E := configurationCoordinateDirection i l
  have hpath : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hcomp :
      HasDerivAt (fun t : ℝ => L (ξ + t • v)) (L' v) 0 := by
    have hh := hL.comp_hasDerivAt_of_eq 0 hpath
      (show ξ = ξ + (0 : ℝ) • v by
        simp only [zero_smul, add_zero])
    exact hh
  have hcenter :
      HasDerivAt (fun t : ℝ => (ξ + t • v) j) (v j) 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (v j)).const_add (ξ j)
  have ht :
      HasDerivAt (fun t : ℝ => translationTestingWeight χ
        (Real.exp (-L (ξ + t • v))) ((ξ + t • v) j) h x)
        ((L' v) * scaledTestingDilation χ (Real.exp (-L ξ)) (ξ j) h x -
          fderiv ℝ
            (translationTestingWeight χ (Real.exp (-L ξ)) (ξ j) h) x (v j)) 0 := by
    have hh := testing_weight_fixed_point_hasDerivAt hcomp hcenter hχ hnear h x
    simpa only [zero_smul, add_zero] using hh
  by_cases hij : i = j
  · subst j
    simpa [v, configurationCoordinateDirection,
      EuclideanSpace.basisFun_apply, coordinatePartial] using ht
  · have hvj : v j = 0 := by
      simp [v, configurationCoordinateDirection, Pi.single_eq_of_ne (Ne.symm hij)]
    simpa [v, hij, hvj] using ht

end RadialPower.Matching
