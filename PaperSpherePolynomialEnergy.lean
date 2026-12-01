/- Source: openai/math, OAI/Geometry/Relativity/CKS/HeatBase.lean.
Selected mathematical dependency segment; original names retained.
Adapted to the verified Lean 4.33.1 project; no axioms added. -/
import PaperSphereHilbert

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
namespace OAI.CKSSphericalHarmonics
open MvPolynomial
open MeasureTheory
lemma rotational_energy {p : Poly} {l : ℕ} (hp : p.IsHomogeneous l)
    (hΔ : laplacian p = 0) :
    ‖toL2 (sphereEval (rotation 0 1 p))‖ ^ 2 +
      ‖toL2 (sphereEval (rotation 0 2 p))‖ ^ 2 +
      ‖toL2 (sphereEval (rotation 1 2 p))‖ ^ 2 =
        eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by
  have h := congrArg (fun q : Poly => inner ℝ (toL2 (sphereEval q)) (toL2 (sphereEval p)))
    (harmonic_rotation_eigenvalue hp hΔ)
  simp only [map_add, map_smul, inner_add_left, inner_smul_left, conj_trivial] at h
  rw [rotation_skew_adjoint 0 1 (by decide), rotation_skew_adjoint 0 2 (by decide),
    rotation_skew_adjoint 1 2 (by decide)] at h
  simp only [real_inner_self_eq_norm_sq] at h
  unfold eigenvalue
  linarith

lemma eigenvalue_nonneg (l : ℕ) : 0 ≤ eigenvalue l := by unfold eigenvalue; positivity
lemma eigenvalue_pos {l : ℕ} (hl : l ≠ 0) : 0 < eigenvalue l := by
  have : 0 < (l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
  unfold eigenvalue
  positivity

lemma rotation_norm_le {p : Poly} {l : ℕ} (hp : p.IsHomogeneous l)
    (hΔ : laplacian p = 0) (i j : Fin 3) :
    ‖toL2 (sphereEval (rotation i j p))‖ ≤
      Real.sqrt (eigenvalue l) * ‖toL2 (sphereEval p)‖ := by
  have he := rotational_energy hp hΔ
  have hs := Real.sq_sqrt (eigenvalue_nonneg l)
  have hsq : ‖toL2 (sphereEval (rotation i j p))‖ ^ 2 ≤
      eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by
    have hn01 := sq_nonneg ‖toL2 (sphereEval (rotation 0 1 p))‖
    have hn02 := sq_nonneg ‖toL2 (sphereEval (rotation 0 2 p))‖
    have hn12 := sq_nonneg ‖toL2 (sphereEval (rotation 1 2 p))‖
    have hrev : ∀ a b : Fin 3, rotation a b p = -rotation b a p := by
      intro a b; simp only [rotation_apply]; ring
    have hdiag : ∀ a : Fin 3, rotation a a p = 0 := by
      intro a; simp [rotation_apply]
    have h01 : ‖toL2 (sphereEval (rotation 0 1 p))‖ ^ 2 ≤
        eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by linarith
    have h02 : ‖toL2 (sphereEval (rotation 0 2 p))‖ ^ 2 ≤
        eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by linarith
    have h12 : ‖toL2 (sphereEval (rotation 1 2 p))‖ ^ 2 ≤
        eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by linarith
    have h10 : ‖toL2 (sphereEval (rotation 1 0 p))‖ ^ 2 ≤
        eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by
      rw [hrev 1 0, map_neg, map_neg, norm_neg]; exact h01
    have h20 : ‖toL2 (sphereEval (rotation 2 0 p))‖ ^ 2 ≤
        eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by
      rw [hrev 2 0, map_neg, map_neg, norm_neg]; exact h02
    have h21 : ‖toL2 (sphereEval (rotation 2 1 p))‖ ^ 2 ≤
        eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by
      rw [hrev 2 1, map_neg, map_neg, norm_neg]; exact h12
    have hdd (a : Fin 3) : ‖toL2 (sphereEval (rotation a a p))‖ ^ 2 ≤
        eigenvalue l * ‖toL2 (sphereEval p)‖ ^ 2 := by
      simp only [hdiag, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (eigenvalue_nonneg l) (sq_nonneg _)
    fin_cases i <;> fin_cases j
    · exact hdd _
    · convert! h01 using 1
    · convert! h02 using 1
    · convert! h10 using 1
    · exact hdd _
    · convert! h12 using 1
    · convert! h20 using 1
    · convert! h21 using 1
    · exact hdd _
  have hn : 0 ≤ Real.sqrt (eigenvalue l) * ‖toL2 (sphereEval p)‖ := by positivity
  nlinarith only [hsq, hs, hn, norm_nonneg (toL2 (sphereEval (rotation i j p)))]

lemma sphereEval_rotation_of_zero {p : Poly} (hp : sphereEval p = 0)
    (i j : Fin 3) (hij : i ≠ j) : sphereEval (rotation i j p) = 0 := by
  have hd := rotationAction_hasDerivAt_zero i j hij p
  have he : (fun t => rotationAction i j t p) = fun _ => 0 := by
    funext t
    ext x
    rw [rotationAction_apply i j hij, hp]
    rfl
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 0)

lemma harmonicSpace_zero_constant (f : C(Sphere, ℝ)) (hf : f ∈ harmonicSpace 0) :
    ∃ c : ℝ, f = c • (1 : C(Sphere, ℝ)) := by
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hf
  have hC := totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp)
  refine ⟨constantCoeff p, ?_⟩
  rw [hC]
  ext x
  simp [sphereEval]

lemma angular_kernel_constant {p : Poly} (hp : sphereEval (angularLaplacian p) = 0) :
    ∃ c : ℝ, sphereEval p = c • (1 : C(Sphere, ℝ)) := by
  have hproj : ∀ l : ℕ, l ≠ 0 → harmonicProjection l (toL2 (sphereEval p)) = 0 := by
    intro l hl
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    rw [Submodule.mem_orthogonal]
    rintro f ⟨cf, ⟨q, ⟨hq, hΔq⟩, rfl⟩, rfl⟩
    have h := angularLaplacian_symmetric q p
    rw [angularLaplacian_apply, harmonic_rotation_eigenvalue hq hΔq, hp] at h
    simp only [map_smul, map_zero, inner_zero_right, inner_smul_left, conj_trivial] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (eigenvalue_pos hl).ne')
  have hs := harmonicProjections_hasSum (toL2 (sphereEval p))
  have he : (fun l => (harmonicProjection l (toL2 (sphereEval p)) : SphereL2)) =
      fun l => if l = 0 then (harmonicProjection 0 (toL2 (sphereEval p)) : SphereL2) else 0 := by
    funext l
    split_ifs with hl
    · subst l; rfl
    · rw [hproj l hl]; rfl
  rw [he] at hs
  have hh := hs.unique (hasSum_ite_eq 0 _)
  obtain ⟨c, hc⟩ := harmonicSpace_zero_constant
    (harmonicCoefficient 0 (toL2 (sphereEval p))) (harmonicCoefficient_mem _ _)
  refine ⟨c, toL2_injective ?_⟩
  rw [hh, ← toL2_harmonicCoefficient, hc]


end OAI.CKSSphericalHarmonics
