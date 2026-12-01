import SharpGraphLowerSourceHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set
open scoped NNReal ContDiff

namespace PlanarArxiv.SchauderBridge

open DifferentialGeometry.Analysis.Schauder
open RadialPower.SharpSchauder
open RadialPower.ProjectionBoundaryGeometry

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem graphLowerSource_holder_of_C2Holder_first_jet
    {S : Set E} (hS : IsCompact S) (hconv : Convex ℝ S)
    {α Kf KD Kchi : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    {η f u : E → ℝ} (hη : ContDiff ℝ 3 η)
    (hu : ContDiffOn ℝ 1 u S)
    (hf : HolderOnWith Kf α f S)
    (hD : HolderOnWith KD α (fderivWithin ℝ u S) S)
    (hχdd : HolderOnWith Kchi α
      (fun x : E => deriv (deriv χ) (x 0)) S) :
    ∃ K : ℝ≥0, HolderOnWith K α (graphLowerSource χ η f u S) S := by
  let p : E → ℝ := fun x => x 0
  let a : E → ℝ := fun x => deriv χ (p x)
  let b : E → ℝ := fun x => deriv (deriv χ) (p x)
  let e : Fin 2 → E := fun i => EuclideanSpace.single i 1
  have hp : ContDiff ℝ 3 p := by
    dsimp [p]
    fun_prop
  have hp₁ : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have ha : ContDiff ℝ 1 a := hχ.deriv'.comp hp₁
  have hpD : ContDiff ℝ 1 (fderiv ℝ p) :=
    hp.fderiv_right (by norm_num)

  -- The chart slope is an independent variable in this coefficient.
  let C : Fin 2 → E × ℝ → ℝ := fun i z =>
    (graphCoefficientField (fun y : ℝ => z.2 * y) (0 : E)
      (DeGiorgi.smoothGradField η z.1)) i
  have hlinear (t y : ℝ) : deriv (fun r : ℝ => t * r) y = t := by
    simp
  have hfield : ContDiff ℝ 2
      (fun z : E × ℝ => graphCoefficientField
        (fun y : ℝ => z.2 * y) (0 : E)) := by
    have ht : ContDiff ℝ 2 (fun z : E × ℝ => z.2) := by
      fun_prop
    simpa only [graphCoefficientField, graphCoefficientCLM,
      Pi.smul_apply', hlinear] using
        (contDiff_const.sub (ht.smul contDiff_const)).add
          ((ht.pow 2).smul contDiff_const)
  have hgrad : ContDiff ℝ 2 (DeGiorgi.smoothGradField η) := by
    unfold DeGiorgi.smoothGradField
    apply (contDiff_piLp 2).mpr
    intro j
    exact (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hfst : ContDiff ℝ 2 (fun z : E × ℝ => z.1) := by
    fun_prop
  have hC (i : Fin 2) : ContDiff ℝ 2 (C i) :=
    (contDiff_piLp 2).mp (hfield.clm_apply (hgrad.comp hfst)) i
  have hC_val (i : Fin 2) (x : E) :
      graphCutoffCoefficient χ η i x = C i (x, a x) := by
    simp only [graphCutoffCoefficient, C, graphCoefficientField,
      graphCoefficientCLM, hlinear, a, p]
  have hC_fun (i : Fin 2) :
      graphCutoffCoefficient χ η i = fun x => C i (x, a x) :=
    funext (hC_val i)

  have ha_apply (x v : E) :
      fderiv ℝ a x v = b x * fderiv ℝ p x v := by
    have hχd : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
    have hχ' : DifferentiableAt ℝ (deriv χ) (p x) :=
      hχd.contDiffAt.differentiableAt (by norm_num)
    have hp' : DifferentiableAt ℝ p x :=
      hp₁.contDiffAt.differentiableAt (by norm_num)
    change fderiv ℝ ((deriv χ) ∘ p) x v =
      deriv (deriv χ) (p x) * fderiv ℝ p x v
    rw [fderiv_comp x hχ' hp']
    rw [ContinuousLinearMap.comp_apply, hχ'.hasDerivAt.hasFDerivAt.fderiv]
    change fderiv ℝ p x v * deriv (deriv χ) (p x) =
      deriv (deriv χ) (p x) * fderiv ℝ p x v
    exact mul_comm _ _
  have hC_der (i : Fin 2) (x v : E) :
      fderiv ℝ (graphCutoffCoefficient χ η i) x v =
        fderiv ℝ (C i) (x, a x) (v, b x * fderiv ℝ p x v) := by
    have ha' : DifferentiableAt ℝ a x :=
      ha.contDiffAt.differentiableAt (by norm_num)
    have hCi' : DifferentiableAt ℝ (C i) (x, a x) :=
      (hC i).contDiffAt.differentiableAt (by norm_num)
    have hpair := (hasFDerivAt_id x).prodMk ha'.hasFDerivAt
    rw [hC_fun i]
    change fderiv ℝ (C i ∘ (fun y => (id y,a y))) x v = _
    rw [(hCi'.hasFDerivAt.comp x hpair).fderiv]
    change fderiv ℝ (C i) (x, a x) (v, fderiv ℝ a x v) = _
    rw [ha_apply]

  -- The source is a C¹ function of the first jet, the chart curvature,
  -- and the forcing, with the base point included among its arguments.
  let Q := (E × (ℝ × (E →L[ℝ] ℝ))) × (ℝ × ℝ)
  let X : Q → E := fun q => q.1.1
  let U : Q → ℝ := fun q => q.1.2.1
  let L : Q → (E →L[ℝ] ℝ) := fun q => q.1.2.2
  let B : Q → ℝ := fun q => q.2.1
  let F : Q → ℝ := fun q => q.2.2
  have hX : ContDiff ℝ 1 X := by dsimp [X, Q]; fun_prop
  have hU : ContDiff ℝ 1 U := by dsimp [U, Q]; fun_prop
  have hL : ContDiff ℝ 1 L := by dsimp [L, Q]; fun_prop
  have hB : ContDiff ℝ 1 B := by dsimp [B, Q]; fun_prop
  have hF : ContDiff ℝ 1 F := by dsimp [F, Q]; fun_prop

  let Z : Q → E × ℝ := fun q => (X q, a (X q))
  let V : Fin 2 → Q → E × ℝ := fun i q =>
    (e i, B q * fderiv ℝ p (X q) (e i))
  have hZ : ContDiff ℝ 1 Z := hX.prodMk (ha.comp hX)
  have hV (i : Fin 2) : ContDiff ℝ 1 (V i) :=
    contDiff_const.prodMk
      (hB.mul ((hpD.comp hX).clm_apply contDiff_const))
  have hvalue (i : Fin 2) :
      ContDiff ℝ 1 (fun q : Q => C i (Z q) * L q (e i)) :=
    (((hC i).of_le (by norm_num)).comp hZ).mul
      (hL.clm_apply contDiff_const)
  have hdirection (i : Fin 2) :
      ContDiff ℝ 1 (fun q : Q => fderiv ℝ (C i) (Z q) (V i q)) :=
    (((hC i).fderiv_right (by norm_num)).comp hZ).clm_apply (hV i)
  have hηX : ContDiff ℝ 1 (fun q : Q => η (X q)) :=
    (hη.of_le (by norm_num)).comp hX
  have hηDX :
      ContDiff ℝ 1 (fun q : Q => fderiv ℝ η (X q) (e 1)) :=
    ((hη.fderiv_right (by norm_num)).comp hX).clm_apply contDiff_const

  let G : Q → ℝ := fun q =>
    η (X q) * F q +
      (-2 * (∑ i : Fin 2, C i (Z q) * L q (e i)) -
        U q * (∑ i : Fin 2, fderiv ℝ (C i) (Z q) (V i q)) -
        B q * (η (X q) * L q (e 1) + U q * fderiv ℝ η (X q) (e 1)))
  have hG : ContDiff ℝ 1 G := by
    simp only [G, Fin.sum_univ_two]
    exact (hηX.mul hF).add
      (((contDiff_const.mul ((hvalue 0).add (hvalue 1))).sub
        (hU.mul ((hdirection 0).add (hdirection 1)))).sub
        (hB.mul ((hηX.mul (hL.clm_apply contDiff_const)).add
          (hU.mul hηDX))))

  obtain ⟨Kx, hx⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
    hS hconv (contDiff_id.contDiffOn : ContDiffOn ℝ 1 (id : E → E) S) hα1
  obtain ⟨Ku, huH⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
    hS hconv hu hα1
  have hx' : HolderOnWith Kx α (id : E → E) S :=
    HolderWith.restrict_iff.mp hx
  have hu' : HolderOnWith Ku α u S :=
    HolderWith.restrict_iff.mp huH
  have hb : HolderOnWith Kchi α b S := hχdd
  let J : E → Q := fun x => ((x, u x, fderivWithin ℝ u S x), (b x, f x))
  have hJ : ∃ K : ℝ≥0, HolderOnWith K α J S :=
    ⟨_, holderOnWith_prodMk
      (holderOnWith_prodMk hx' (holderOnWith_prodMk hu' hD))
      (holderOnWith_prodMk hb hf)⟩
  obtain ⟨KJ, hJ⟩ := hJ
  obtain ⟨K, hK⟩ := exists_holderOnWith_comp_of_contDiffOn_isCompact
    hS isOpen_univ hJ hα (mapsTo_univ J S) hG.contDiffOn
  have hsource : (fun x => G (J x)) = graphLowerSource χ η f u S := by
    funext x
    simp only [G, J, X, U, L, B, F, Z, V, graphLowerSource, graphLowerJet]
    simp only [hC_val, hC_der, e, b, p]
  exact ⟨K, hsource ▸ hK⟩

end PlanarArxiv.SchauderBridge
