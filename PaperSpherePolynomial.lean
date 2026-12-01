/- Source: openai/math, OAI/Geometry/Relativity/CKS/HeatBase.lean.
Selected mathematical dependency segment; original names retained.
Adapted to the verified Lean 4.33.1 project; no axioms added. -/
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace OAI.CKSSphericalHarmonics
open MvPolynomial
abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := ↥(Metric.sphere (0 : Ambient) 1)
abbrev surfaceMeasure : MeasureTheory.Measure Sphere :=
  (MeasureTheory.volume : MeasureTheory.Measure Ambient).toSphere

abbrev Poly := MvPolynomial (Fin 3) ℝ

def radiusSq : Poly := ∑ i : Fin 3, X i ^ 2

def laplacian : Poly →ₗ[ℝ] Poly :=
  ∑ i : Fin 3, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

def radialHarmonicSpan (n : ℕ) : Submodule ℝ Poly :=
  Submodule.span ℝ {p | ∃ j l : ℕ, ∃ h : Poly,
    h.IsHomogeneous l ∧ laplacian h = 0 ∧ 2 * j + l = n ∧
      p = radiusSq ^ j * h}

lemma laplacian_apply (p : Poly) :
    laplacian p = ∑ i : Fin 3, pderiv i (pderiv i p) := by
  simp [laplacian]

lemma radiusSq_homogeneous : radiusSq.IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i hi
  exact isHomogeneous_X_pow i 2

lemma pderiv_radiusSq (i : Fin 3) : pderiv i radiusSq = 2 * X i := by
  fin_cases i <;> simp [radiusSq, Fin.sum_univ_three]

lemma laplacian_homogeneous {p : Poly} {n : ℕ} (hp : p.IsHomogeneous n) :
    (laplacian p).IsHomogeneous (n - 2) := by
  rw [laplacian_apply]
  apply IsHomogeneous.sum
  intro i hi
  simpa [Nat.sub_sub] using (hp.pderiv (i := i)).pderiv (i := i)

lemma laplacian_radiusSq_mul (p : Poly) :
    laplacian (radiusSq * p) = radiusSq * laplacian p +
      4 * (∑ i : Fin 3, X i * pderiv i p) + 6 * p := by
  simp only [laplacian_apply, pderiv_mul, pderiv_radiusSq, map_add,
    pderiv_X_self, Derivation.map_natCast, show (2 : Poly) = (2 : ℕ) by rfl]
  simp only [Fin.sum_univ_three]
  ring

lemma laplacian_radiusSq_mul_homogeneous {p : Poly} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    laplacian (radiusSq * p) = radiusSq * laplacian p + (4 * (n : ℝ) + 6) • p := by
  rw [laplacian_radiusSq_mul, hp.sum_X_mul_pderiv]
  simp only [nsmul_eq_mul, smul_eq_C_mul, map_add, map_mul, map_natCast, map_ofNat]
  ring

lemma laplacian_radial_power {h : Poly} {l : ℕ}
    (hh : h.IsHomogeneous l) (hΔ : laplacian h = 0) (j : ℕ) :
    laplacian (radiusSq ^ (j + 1) * h) =
      ((2 * (j : ℝ) + 2) * (2 * (l : ℝ) + 2 * (j : ℝ) + 3)) •
        (radiusSq ^ j * h) := by
  induction j with
  | zero =>
    rw [pow_one, laplacian_radiusSq_mul_homogeneous hh, hΔ]
    simp only [mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero, add_zero]
    congr 1
    ring
  | succ j ih =>
    have hg := (radiusSq_homogeneous.pow (j + 1)).mul hh
    have hmul : radiusSq * (radiusSq ^ j * h) = radiusSq ^ (j + 1) * h := by ring
    calc
      laplacian (radiusSq ^ (j + 1 + 1) * h) =
          laplacian (radiusSq * (radiusSq ^ (j + 1) * h)) := by congr 1; ring
      _ = radiusSq * laplacian (radiusSq ^ (j + 1) * h) +
          (4 * ((2 * (j + 1) + l : ℕ) : ℝ) + 6) • (radiusSq ^ (j + 1) * h) :=
        laplacian_radiusSq_mul_homogeneous hg
      _ = (((2 * (j : ℝ) + 2) * (2 * (l : ℝ) + 2 * (j : ℝ) + 3)) +
          (4 * ((2 * (j + 1) + l : ℕ) : ℝ) + 6)) •
            (radiusSq ^ (j + 1) * h) := by
        rw [ih, mul_smul_comm, hmul, ← add_smul]
      _ = _ := by congr 1; push_cast; ring

lemma radialHarmonicSpan_le_homogeneous (n : ℕ) :
    radialHarmonicSpan n ≤ homogeneousSubmodule (Fin 3) ℝ n := by
  apply Submodule.span_le.mpr
  rintro p ⟨j, l, h, hh, hΔ, hn, rfl⟩
  change (radiusSq ^ j * h).IsHomogeneous n
  rw [← hn]
  exact (radiusSq_homogeneous.pow j).mul hh

lemma harmonic_mem_radialHarmonicSpan {h : Poly} {n : ℕ}
    (hh : h.IsHomogeneous n) (hΔ : laplacian h = 0) :
    h ∈ radialHarmonicSpan n := by
  apply Submodule.subset_span
  refine ⟨0, n, h, hh, hΔ, by omega, ?_⟩
  simp

lemma radialHarmonicSpan_le_map_laplacian (n : ℕ) :
    radialHarmonicSpan n ≤ (radialHarmonicSpan (n + 2)).map laplacian := by
  apply Submodule.span_le.mpr
  rintro p ⟨j, l, h, hh, hΔ, hn, rfl⟩
  let a : ℝ := (2 * (j : ℝ) + 2) * (2 * (l : ℝ) + 2 * (j : ℝ) + 3)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  refine ⟨a⁻¹ • (radiusSq ^ (j + 1) * h), ?_, ?_⟩
  · apply (radialHarmonicSpan (n + 2)).smul_mem
    apply Submodule.subset_span
    exact ⟨j + 1, l, h, hh, hΔ, by omega, rfl⟩
  · rw [map_smul, laplacian_radial_power hh hΔ, smul_smul]
    change (a⁻¹ * a) • _ = _
    simp [ha]

lemma laplacian_homogeneous_low {p : Poly} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : n < 2) : laplacian p = 0 := by
  rw [laplacian_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hd := hp.pderiv (i := i)
  have hdeg : n - 1 = 0 := by omega
  rw [hdeg] at hd
  have hC : pderiv i p = C ((pderiv i p).coeff 0) := by
    apply totalDegree_eq_zero_iff_eq_C.mp
    exact (totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hd
  rw [hC, pderiv_C]

theorem harmonic_radial_decomposition (n : ℕ) :
    homogeneousSubmodule (Fin 3) ℝ n ≤ radialHarmonicSpan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp
    change p.IsHomogeneous n at hp
    by_cases hn : n < 2
    · exact harmonic_mem_radialHarmonicSpan hp (laplacian_homogeneous_low hp hn)
    · have hlt : n - 2 < n := by omega
      have hpΔ : laplacian p ∈ radialHarmonicSpan (n - 2) :=
        ih (n - 2) hlt (laplacian_homogeneous hp)
      have hpre := radialHarmonicSpan_le_map_laplacian (n - 2) hpΔ
      obtain ⟨q, hq, hqΔ⟩ := hpre
      have hn' : n - 2 + 2 = n := by omega
      rw [hn'] at hq
      have hqhom : q.IsHomogeneous n := radialHarmonicSpan_le_homogeneous n hq
      have hhΔ : laplacian (p - q) = 0 := by rw [map_sub, hqΔ, sub_self]
      have hh := harmonic_mem_radialHarmonicSpan (hp.sub hqhom) hhΔ
      simpa using (radialHarmonicSpan n).add_mem hh hq

def rotation (i j : Fin 3) : Derivation ℝ Poly Poly :=
  (X i : Poly) • (pderiv j : Derivation ℝ Poly Poly) -
    (X j : Poly) • (pderiv i : Derivation ℝ Poly Poly)

def euler : Derivation ℝ Poly Poly :=
  ∑ i : Fin 3, (X i : Poly) • (pderiv i : Derivation ℝ Poly Poly)

lemma rotation_apply (i j : Fin 3) (p : Poly) :
    rotation i j p = X i * pderiv j p - X j * pderiv i p := by
  simp [rotation, smul_eq_mul]

lemma euler_apply (p : Poly) : euler p = ∑ i : Fin 3, X i * pderiv i p := by
  simp [euler, Fin.sum_univ_three, smul_eq_mul]

lemma euler_homogeneous {p : Poly} {n : ℕ} (hp : p.IsHomogeneous n) :
    euler p = (n : ℝ) • p := by
  rw [euler_apply, hp.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul ℝ]

lemma pderiv_commute (i j : Fin 3) (p : Poly) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp_all [map_add, pderiv_X] <;> ring

lemma laplacian_X_mul (i : Fin 3) (p : Poly) :
    laplacian (X i * p) = X i * laplacian p + 2 * pderiv i p := by
  fin_cases i <;>
    simp [laplacian_apply, Fin.sum_univ_three, map_add, pderiv_X] <;> ring

lemma laplacian_pderiv (i : Fin 3) (p : Poly) :
    laplacian (pderiv i p) = pderiv i (laplacian p) := by
  simp only [laplacian_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pderiv_commute j i p, pderiv_commute j i (pderiv j p)]

lemma laplacian_rotation (i j : Fin 3) (p : Poly) :
    laplacian (rotation i j p) = rotation i j (laplacian p) := by
  rw [rotation_apply, map_sub, laplacian_X_mul, laplacian_X_mul,
    laplacian_pderiv, laplacian_pderiv, rotation_apply, pderiv_commute i j p]
  ring

lemma rotation_homogeneous (i j : Fin 3) {p : Poly} {n : ℕ}
    (hp : p.IsHomogeneous n) : (rotation i j p).IsHomogeneous n := by
  cases n with
  | zero =>
    have hC := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp)
    rw [hC, rotation_apply]
    simpa using (isHomogeneous_zero (σ := Fin 3) (R := ℝ) 0)
  | succ n =>
    rw [rotation_apply]
    have hi := (isHomogeneous_X (R := ℝ) i).mul (hp.pderiv (i := j))
    have hj := (isHomogeneous_X (R := ℝ) j).mul (hp.pderiv (i := i))
    simpa [Nat.add_comm] using hi.sub hj

lemma rotation_casimir (p : Poly) :
    rotation 0 1 (rotation 0 1 p) + rotation 0 2 (rotation 0 2 p) +
      rotation 1 2 (rotation 1 2 p) =
      radiusSq * laplacian p - euler (euler p) - euler p := by
  simp [rotation_apply, euler_apply, laplacian_apply, radiusSq,
    Fin.sum_univ_three, map_add, map_sub, pderiv_X]
  ring

theorem harmonic_rotation_eigenvalue {h : Poly} {l : ℕ}
    (hh : h.IsHomogeneous l) (hΔ : laplacian h = 0) :
    rotation 0 1 (rotation 0 1 h) + rotation 0 2 (rotation 0 2 h) +
      rotation 1 2 (rotation 1 2 h) = -((l : ℝ) * ((l : ℝ) + 1)) • h := by
  rw [rotation_casimir, hΔ, euler_homogeneous hh, Derivation.map_smul, euler_homogeneous hh]
  simp only [mul_zero, zero_sub, smul_smul, ← neg_smul, ← sub_smul]
  congr 1
  ring

def sphereCoordinate (i : Fin 3) : C(Sphere, ℝ) :=
  ⟨fun x => x.1 i, (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩

def sphereEval : Poly →ₐ[ℝ] C(Sphere, ℝ) := aeval sphereCoordinate

def harmonicPolynomials (l : ℕ) : Submodule ℝ Poly :=
  homogeneousSubmodule (Fin 3) ℝ l ⊓ LinearMap.ker laplacian

def harmonicSpace (l : ℕ) : Submodule ℝ C(Sphere, ℝ) :=
  (harmonicPolynomials l).map sphereEval.toLinearMap

lemma sphereEval_X (i : Fin 3) : sphereEval (X i) = sphereCoordinate i :=
  aeval_X _ _

lemma sphereEval_radiusSq : sphereEval radiusSq = 1 := by
  ext x
  simp only [radiusSq, map_sum, map_pow, sphereEval_X, ContinuousMap.sum_apply,
    ContinuousMap.pow_apply, ContinuousMap.one_apply, sphereCoordinate]
  have hx : ‖x.1‖ = 1 := by simp
  change (∑ i : Fin 3, x.1 i ^ 2) = 1
  simpa [hx] using (EuclideanSpace.real_norm_sq_eq x.1).symm

lemma polynomialRestrictions_separate : sphereEval.range.SeparatesPoints := by
  intro x y hxy
  have hcoord : ∃ i : Fin 3, x.1 i ≠ y.1 i := by
    by_contra! h
    apply hxy
    apply Subtype.ext
    exact PiLp.ext h
  obtain ⟨i, hi⟩ := hcoord
  exact ⟨sphereCoordinate i, ⟨sphereCoordinate i, ⟨X i, sphereEval_X i⟩, rfl⟩, hi⟩

lemma radialRestriction_mem_harmonicSpan (n : ℕ) :
    radialHarmonicSpan n ≤
      (⨆ l : ℕ, harmonicSpace l).comap sphereEval.toLinearMap := by
  apply Submodule.span_le.mpr
  rintro p ⟨j, l, h, hh, hΔ, hn, rfl⟩
  change sphereEval (radiusSq ^ j * h) ∈ ⨆ l : ℕ, harmonicSpace l
  rw [map_mul, map_pow, sphereEval_radiusSq, one_pow, one_mul]
  exact (le_iSup (fun l => harmonicSpace l) l) ⟨h, ⟨hh, hΔ⟩, rfl⟩

lemma polynomialRestriction_mem_harmonicSpan (p : Poly) :
    sphereEval p ∈ ⨆ l : ℕ, harmonicSpace l := by
  rw [← sum_homogeneousComponent p, map_sum]
  apply Submodule.sum_mem
  intro n hn
  exact radialRestriction_mem_harmonicSpan n
    (harmonic_radial_decomposition n (homogeneousComponent_mem n p))

theorem spherical_harmonics_dense :
    (⨆ l : ℕ, harmonicSpace l).topologicalClosure = ⊤ := by
  apply top_unique
  intro f hf
  have h := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    sphereEval.range polynomialRestrictions_separate f
  exact (closure_mono (show (sphereEval.range : Set C(Sphere, ℝ)) ⊆
      ((⨆ l : ℕ, harmonicSpace l : Submodule ℝ C(Sphere, ℝ)) : Set C(Sphere, ℝ)) from by
    rintro g ⟨p, rfl⟩
    exact polynomialRestriction_mem_harmonicSpan p)) h

instance harmonicPolynomials_finite (l : ℕ) :
    Module.Finite ℝ (harmonicPolynomials l) :=
  Module.Finite.iff_fg.mpr
    ((homogeneousSubmodule_fg (Fin 3) ℝ l).of_le inf_le_left)

instance harmonicSpace_finite (l : ℕ) : Module.Finite ℝ (harmonicSpace l) :=
  Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp (harmonicPolynomials_finite l)).map sphereEval.toLinearMap)


end OAI.CKSSphericalHarmonics
