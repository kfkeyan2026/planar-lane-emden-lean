/- Source: openai/math, OAI/Geometry/Relativity/CKS/HeatBase.lean.
Selected mathematical dependency segment; original names retained.
Adapted to the verified Lean 4.33.1 project; no axioms added. -/
import PaperSpherePolynomial

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
namespace OAI.CKSSphericalHarmonics
open MvPolynomial
open MeasureTheory

abbrev SphereL2 := Lp ℝ 2 surfaceMeasure

def toL2 : C(Sphere, ℝ) →L[ℝ] SphereL2 := ContinuousMap.toLp 2 surfaceMeasure ℝ

def harmonicL2 (l : ℕ) : Submodule ℝ SphereL2 :=
  (harmonicSpace l).map toL2.toLinearMap

instance harmonicL2_finite (l : ℕ) : Module.Finite ℝ (harmonicL2 l) :=
  Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp (harmonicSpace_finite l)).map toL2.toLinearMap)

def harmonicProjection (l : ℕ) : SphereL2 →L[ℝ] harmonicL2 l :=
  (harmonicL2 l).orthogonalProjectionOnto

lemma harmonicProjection_norm_le (l : ℕ) (f : SphereL2) :
    ‖harmonicProjection l f‖ ≤ ‖f‖ :=
  (harmonicL2 l).norm_orthogonalProjectionOnto_apply_le f

theorem spherical_harmonics_L2_dense :
    (⨆ l : ℕ, harmonicL2 l).topologicalClosure = ⊤ := by
  have hmap := Submodule.topologicalClosure_map toL2 (⨆ l : ℕ, harmonicSpace l)
  rw [spherical_harmonics_dense, Submodule.map_top, Submodule.map_iSup] at hmap
  have hclosed := (⨆ l : ℕ, harmonicL2 l).isClosed_topologicalClosure
  have hd : DenseRange toL2 := ContinuousMap.toLp_denseRange ℝ surfaceMeasure ℝ (by norm_num)
  apply top_unique
  intro f hf
  apply closure_minimal (t := ((⨆ l : ℕ, harmonicL2 l).topologicalClosure : Set SphereL2))
    (s := Set.range toL2) ?_ hclosed (hd f)
  rintro g ⟨c, rfl⟩
  exact hmap ⟨c, rfl⟩

lemma toL2_injective : Function.Injective toL2 :=
  ContinuousMap.toLp_injective surfaceMeasure

def harmonicContinuousEquiv (l : ℕ) : harmonicSpace l ≃ₗ[ℝ] harmonicL2 l :=
  Submodule.equivMapOfInjective toL2.toLinearMap toL2_injective (harmonicSpace l)

def harmonicCoefficient (l : ℕ) : SphereL2 →L[ℝ] C(Sphere, ℝ) :=
  (harmonicSpace l).subtypeL.comp
    ((harmonicContinuousEquiv l).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (harmonicProjection l))

lemma harmonicCoefficient_mem (l : ℕ) (f : SphereL2) :
    harmonicCoefficient l f ∈ harmonicSpace l :=
  ((harmonicContinuousEquiv l).symm (harmonicProjection l f)).property

lemma toL2_harmonicCoefficient (l : ℕ) (f : SphereL2) :
    toL2 (harmonicCoefficient l f) = (harmonicProjection l f : SphereL2) := by
  exact congrArg Subtype.val
    ((harmonicContinuousEquiv l).apply_symm_apply (harmonicProjection l f))

open scoped Pointwise
def sphereHome (u : Ambient ≃ₗᵢ[ℝ] Ambient) : Sphere ≃ₜ Sphere :=
  u.toHomeomorph.subtype (fun x => by
    simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.coe_toHomeomorph,
      u.norm_map])

lemma sphereHome_val (u : Ambient ≃ₗᵢ[ℝ] Ambient) (x : Sphere) :
    (sphereHome u x).1 = u x.1 := rfl

lemma volume_preimage_isometry (u : Ambient ≃ₗᵢ[ℝ] Ambient) (s : Set Ambient) :
    (volume : Measure Ambient) (u ⁻¹' s) = volume s := by
  have hm := u.toHomeomorph.toMeasurableEquiv.map_apply (μ := volume) s
  change (Measure.map u volume) s = volume (u ⁻¹' s) at hm
  rw [u.measurePreserving.map_eq] at hm
  exact hm.symm

lemma sphereCone_preimage (u : Ambient ≃ₗᵢ[ℝ] Ambient) (s : Set Sphere) :
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereHome u ⁻¹' s)) =
      u ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨r, hr, u v.1, ⟨sphereHome u v, hv, rfl⟩, (u.map_smul r v.1).symm⟩
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hx⟩
    refine ⟨r, hr, u.symm v.1, ⟨sphereHome u.symm v, ?_, rfl⟩, ?_⟩
    · change sphereHome u (sphereHome u.symm v) ∈ s
      have h : sphereHome u (sphereHome u.symm v) = v := by
        apply Subtype.ext
        exact u.apply_symm_apply v.1
      simpa [h] using hv
    · apply u.injective
      simpa using hx

theorem sphereHome_measurePreserving (u : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (sphereHome u) surfaceMeasure surfaceMeasure := by
  refine ⟨(sphereHome u).continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereHome u).continuous.measurable hs,
    Measure.toSphere_apply' _ (hs.preimage (sphereHome u).continuous.measurable),
    Measure.toSphere_apply' _ hs, sphereCone_preimage, volume_preimage_isometry]

def planeRotationMap (i j : Fin 3) (t : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun x := WithLp.toLp 2 (fun k =>
    if k = i then Real.cos t * x i - Real.sin t * x j
    else if k = j then Real.sin t * x i + Real.cos t * x j else x k)
  map_add' x y := by
    apply PiLp.ext
    intro k
    dsimp
    split_ifs <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro k
    dsimp
    split_ifs <;> ring

lemma planeRotationMap_apply (i j k : Fin 3) (t : ℝ) (x : Ambient) :
    planeRotationMap i j t x k =
      if k = i then Real.cos t * x i - Real.sin t * x j
      else if k = j then Real.sin t * x i + Real.cos t * x j else x k := rfl

lemma planeRotationMap_norm (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (x : Ambient) :
    ‖planeRotationMap i j t x‖ = ‖x‖ := by
  have hs : ‖planeRotationMap i j t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have h := congrArg (fun z : ℝ => z * (x i ^ 2 + x j ^ 2))
      (Real.cos_sq_add_sin_sq t)
    ring_nf at h
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.sum_univ_three, planeRotationMap_apply] <;> nlinarith
  nlinarith only [hs, norm_nonneg (planeRotationMap i j t x), norm_nonneg x]

lemma planeRotationMap_neg (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (x : Ambient) :
    planeRotationMap i j (-t) (planeRotationMap i j t x) = x := by
  apply PiLp.ext
  intro k
  by_cases hi : k = i
  · subst k
    simp [planeRotationMap_apply, hij.symm]
    linear_combination (x i) * (Real.cos_sq_add_sin_sq t)
  · by_cases hj : k = j
    · subst k
      simp [planeRotationMap_apply, hij.symm]
      linear_combination (x j) * (Real.cos_sq_add_sin_sq t)
    · simp [planeRotationMap_apply, hi, hj]

def planeRotation (i j : Fin 3) (hij : i ≠ j) (t : ℝ) :
    Ambient ≃ₗᵢ[ℝ] Ambient where
  toLinearEquiv :=
    { planeRotationMap i j t with
      invFun := planeRotationMap i j (-t)
      left_inv := planeRotationMap_neg i j hij t
      right_inv := by intro x; simpa using planeRotationMap_neg i j hij (-t) x }
  norm_map' := planeRotationMap_norm i j hij t

lemma planeRotation_apply (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (x : Ambient) :
    planeRotation i j hij t x = planeRotationMap i j t x := rfl


def rotatedCoordinate (i j : Fin 3) (t : ℝ) (k : Fin 3) : C(Sphere, ℝ) :=
  if k = i then Real.cos t • sphereCoordinate i - Real.sin t • sphereCoordinate j
  else if k = j then Real.sin t • sphereCoordinate i + Real.cos t • sphereCoordinate j
  else sphereCoordinate k

def rotationAction (i j : Fin 3) (t : ℝ) : Poly →ₐ[ℝ] C(Sphere, ℝ) :=
  aeval (rotatedCoordinate i j t)

lemma rotationAction_zero (i j : Fin 3) : rotationAction i j 0 = sphereEval := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [rotationAction, sphereEval, aeval_X, rotatedCoordinate, Real.cos_zero,
    Real.sin_zero, one_smul, zero_smul, sub_zero, zero_add]
  split_ifs with hi hj
  · subst k; rfl
  · subst k; rfl
  · rfl

lemma rotationAction_apply (i j : Fin 3) (hij : i ≠ j) (t : ℝ)
    (p : Poly) (x : Sphere) :
    rotationAction i j t p x = sphereEval p (sphereHome (planeRotation i j hij t) x) := by
  have h : (ContinuousMap.evalAlgHom ℝ ℝ x).comp (rotationAction i j t) =
      (ContinuousMap.evalAlgHom ℝ ℝ (sphereHome (planeRotation i j hij t) x)).comp
        sphereEval := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, ContinuousMap.evalAlgHom_apply, rotationAction,
      aeval_X, sphereEval]
    change rotatedCoordinate i j t k x = (planeRotationMap i j t x.1) k
    rw [planeRotationMap_apply]
    simp only [rotatedCoordinate]
    split_ifs <;> rfl
  exact congrArg (fun f : Poly →ₐ[ℝ] ℝ => f p) h

lemma rotatedCoordinate_hasDerivAt_zero (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    HasDerivAt (fun t => rotatedCoordinate i j t k)
      (sphereEval (rotation i j (X k))) 0 := by
  have hs := (Real.hasDerivAt_sin (0 : ℝ))
  have hc := (Real.hasDerivAt_cos (0 : ℝ))
  by_cases hi : k = i
  · subst k
    convert! (hc.smul_const (sphereCoordinate i)).sub
        (hs.smul_const (sphereCoordinate j)) using 1 <;>
      simp [rotatedCoordinate, rotation_apply, hij, pderiv_X, sphereEval_X]
    rfl
  · by_cases hj : k = j
    · subst k
      convert! (hs.smul_const (sphereCoordinate i)).add
          (hc.smul_const (sphereCoordinate j)) using 1 <;>
        simp [rotatedCoordinate, rotation_apply, hij.symm, pderiv_X, sphereEval_X]
      rfl
    · simpa [rotatedCoordinate, rotation_apply, hi, hj, Ne.symm hi, Ne.symm hj,
        pderiv_X] using hasDerivAt_const (0 : ℝ) (sphereCoordinate k)

lemma rotationAction_hasDerivAt_zero (i j : Fin 3) (hij : i ≠ j) (p : Poly) :
    HasDerivAt (fun t => rotationAction i j t p) (sphereEval (rotation i j p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [rotationAction, rotation_apply] using
      hasDerivAt_const (0 : ℝ) (algebraMap ℝ C(Sphere, ℝ) a)
  | add p q hp hq =>
    convert! hp.add hq using 1 <;> simp only [map_add]
    rfl
  | mul_X p k hp =>
    have hk : HasDerivAt (fun t => rotationAction i j t (X k))
        (sphereEval (rotation i j (X k))) 0 :=
      by simpa only [rotationAction, aeval_X] using
        rotatedCoordinate_hasDerivAt_zero i j hij k
    convert! hp.mul hk using 1
    · funext t; exact map_mul (rotationAction i j t) p (X k)
    · rw [Derivation.leibniz, map_add]
      simp only [smul_eq_mul, map_mul, rotationAction_zero]
      ring

def sphereIntegral : C(Sphere, ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ (toL2 1)).comp toL2

lemma sphereIntegral_apply (f : C(Sphere, ℝ)) :
    sphereIntegral f = ∫ x, f x ∂surfaceMeasure := by
  change inner ℝ (toL2 1) (toL2 f) = _
  rw [toL2, MeasureTheory.ContinuousMap.inner_toLp]
  simp

lemma sphereIntegral_rotationAction (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (p : Poly) :
    sphereIntegral (rotationAction i j t p) = sphereIntegral (sphereEval p) := by
  rw [sphereIntegral_apply, sphereIntegral_apply]
  simp only [rotationAction_apply i j hij]
  exact (sphereHome_measurePreserving (planeRotation i j hij t)).integral_comp
    (sphereHome (planeRotation i j hij t)).measurableEmbedding (sphereEval p)

theorem sphereIntegral_rotation (i j : Fin 3) (hij : i ≠ j) (p : Poly) :
    sphereIntegral (sphereEval (rotation i j p)) = 0 := by
  have hd := sphereIntegral.hasFDerivAt.comp_hasDerivAt 0
    (rotationAction_hasDerivAt_zero i j hij p)
  have he : (fun t => sphereIntegral (rotationAction i j t p)) =
      fun _ => sphereIntegral (sphereEval p) := by
    funext t
    exact sphereIntegral_rotationAction i j hij t p
  change HasDerivAt (fun t => sphereIntegral (rotationAction i j t p)) _ 0 at hd
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 _)

lemma inner_sphereEval (p q : Poly) :
    inner ℝ (toL2 (sphereEval p)) (toL2 (sphereEval q)) =
      sphereIntegral (sphereEval (p * q)) := by
  rw [sphereIntegral_apply]
  change inner ℝ (ContinuousMap.toLp 2 surfaceMeasure ℝ (sphereEval p))
    (ContinuousMap.toLp 2 surfaceMeasure ℝ (sphereEval q)) = _
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  simp [map_mul, mul_comm]

theorem rotation_skew_adjoint (i j : Fin 3) (hij : i ≠ j) (p q : Poly) :
    inner ℝ (toL2 (sphereEval (rotation i j p))) (toL2 (sphereEval q)) =
      -inner ℝ (toL2 (sphereEval p)) (toL2 (sphereEval (rotation i j q))) := by
  have h := sphereIntegral_rotation i j hij (p * q)
  rw [Derivation.leibniz] at h
  simp only [smul_eq_mul, map_add] at h
  rw [inner_sphereEval, inner_sphereEval]
  rw [mul_comm q] at h
  linarith

def angularLaplacian : Poly →ₗ[ℝ] Poly :=
  ((rotation 0 1).toLinearMap.comp (rotation 0 1).toLinearMap) +
  ((rotation 0 2).toLinearMap.comp (rotation 0 2).toLinearMap) +
  ((rotation 1 2).toLinearMap.comp (rotation 1 2).toLinearMap)

lemma angularLaplacian_apply (p : Poly) :
    angularLaplacian p = rotation 0 1 (rotation 0 1 p) +
      rotation 0 2 (rotation 0 2 p) + rotation 1 2 (rotation 1 2 p) := rfl

lemma rotation_square_symmetric (i j : Fin 3) (hij : i ≠ j) (p q : Poly) :
    inner ℝ (toL2 (sphereEval (rotation i j (rotation i j p)))) (toL2 (sphereEval q)) =
      inner ℝ (toL2 (sphereEval p)) (toL2 (sphereEval (rotation i j (rotation i j q)))) := by
  rw [rotation_skew_adjoint i j hij, rotation_skew_adjoint i j hij, neg_neg]

lemma angularLaplacian_symmetric (p q : Poly) :
    inner ℝ (toL2 (sphereEval (angularLaplacian p))) (toL2 (sphereEval q)) =
      inner ℝ (toL2 (sphereEval p)) (toL2 (sphereEval (angularLaplacian q))) := by
  simp only [angularLaplacian_apply, map_add, inner_add_left, inner_add_right]
  rw [rotation_square_symmetric 0 1 (by decide),
    rotation_square_symmetric 0 2 (by decide), rotation_square_symmetric 1 2 (by decide)]

def eigenvalue (l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ) + 1)

lemma eigenvalue_injective : Function.Injective eigenvalue := by
  intro l m h
  apply Nat.cast_injective (R := ℝ)
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  change (l : ℝ) * ((l : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) at h
  rcases lt_trichotomy (l : ℝ) (m : ℝ) with hlt | heq | hgt
  · nlinarith
  · exact heq
  · nlinarith

lemma different_harmonics_inner_zero {l m : ℕ} (hlm : l ≠ m) {p q : Poly}
    (hp : p.IsHomogeneous l) (hΔp : laplacian p = 0)
    (hq : q.IsHomogeneous m) (hΔq : laplacian q = 0) :
    inner ℝ (toL2 (sphereEval p)) (toL2 (sphereEval q)) = 0 := by
  have h := angularLaplacian_symmetric p q
  rw [angularLaplacian_apply, harmonic_rotation_eigenvalue hp hΔp,
    angularLaplacian_apply, harmonic_rotation_eigenvalue hq hΔq] at h
  simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at h
  have he : eigenvalue l ≠ eigenvalue m := fun e => hlm (eigenvalue_injective e)
  have hz : (eigenvalue l - eigenvalue m) *
      inner ℝ (toL2 (sphereEval p)) (toL2 (sphereEval q)) = 0 := by
    dsimp [eigenvalue]
    linarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)

theorem harmonicL2_orthogonal {l m : ℕ} (hlm : l ≠ m) :
    (harmonicL2 l).IsOrtho (harmonicL2 m) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro f ⟨cf, ⟨p, ⟨hp, hΔp⟩, rfl⟩, rfl⟩
    g ⟨cg, ⟨q, ⟨hq, hΔq⟩, rfl⟩, rfl⟩
  exact different_harmonics_inner_zero hlm hp hΔp hq hΔq

lemma harmonicL2_orthogonalFamily :
    OrthogonalFamily ℝ (fun l => harmonicL2 l) (fun l => (harmonicL2 l).subtypeₗᵢ) := by
  intro l m hlm f g
  exact (harmonicL2_orthogonal hlm).inner_eq f.property g.property

theorem harmonicHilbertSum :
    IsHilbertSum ℝ (fun l => harmonicL2 l) (fun l => (harmonicL2 l).subtypeₗᵢ) :=
  IsHilbertSum.mkInternal harmonicL2 harmonicL2_orthogonalFamily
    (by rw [spherical_harmonics_L2_dense])

lemma harmonicProjection_other {l m : ℕ} (hlm : l ≠ m) (f : harmonicL2 m) :
    harmonicProjection l (f : SphereL2) = 0 := by
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  exact (harmonicL2_orthogonal hlm).symm f.property

lemma harmonicHilbertSum_coefficient (f : SphereL2) (l : ℕ) :
    harmonicHilbertSum.linearIsometryEquiv f l = harmonicProjection l f := by
  let w := harmonicHilbertSum.linearIsometryEquiv f
  have hs : HasSum (fun m => ((w m : harmonicL2 m) : SphereL2)) f := by
    simpa [w] using harmonicHilbertSum.hasSum_linearIsometryEquiv_symm w
  have hsp := (harmonicProjection l).hasSum hs
  have hr : (fun m => harmonicProjection l (w m : SphereL2)) =
      fun m => if m = l then w l else 0 := by
    funext m
    split_ifs with hml
    · subst m
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
    · exact harmonicProjection_other (Ne.symm hml) (w m)
  rw [hr] at hsp
  exact (hasSum_ite_eq l (w l)).unique hsp

theorem harmonicProjections_hasSum (f : SphereL2) :
    HasSum (fun l => (harmonicProjection l f : SphereL2)) f := by
  have hs := harmonicHilbertSum.hasSum_linearIsometryEquiv_symm
    (harmonicHilbertSum.linearIsometryEquiv f)
  convert! hs using 1
  · funext l
    simp only [harmonicHilbertSum_coefficient]
    rfl
  · exact (harmonicHilbertSum.linearIsometryEquiv.symm_apply_apply f).symm

lemma rotation_harmonic {p : Poly} {l : ℕ} (hp : p.IsHomogeneous l)
    (hΔ : laplacian p = 0) (i j : Fin 3) :
    (rotation i j p).IsHomogeneous l ∧ laplacian (rotation i j p) = 0 := by
  exact ⟨rotation_homogeneous i j hp, by rw [laplacian_rotation, hΔ, map_zero]⟩


end OAI.CKSSphericalHarmonics
