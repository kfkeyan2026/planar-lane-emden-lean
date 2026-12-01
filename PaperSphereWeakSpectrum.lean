import PaperSpherePolynomialEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics MvPolynomial

/-- Distributional spherical eigen-equation tested against all polynomial
restrictions. The spectral parameter is normalized for the Liouville bubble. -/
def WeakEigenfunction (lam:ℝ) (f:SphereL2) : Prop :=
  ∀p:Poly, inner ℝ f (toL2 (sphereEval (angularLaplacian p))) =
    -(2*lam)*inner ℝ f (toL2 (sphereEval p))

/-- Every non-resonant spherical harmonic projection of a genuine weak
eigenfunction vanishes. The harmonic decomposition is the actual sphere L2 one. -/
theorem weak_eigenfunction_projection_zero {lam:ℝ} {f:SphereL2}
    (hf:WeakEigenfunction lam f) {l:ℕ} (hl:eigenvalue l≠2*lam) :
    harmonicProjection l f=0 := by
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  rw [Submodule.mem_orthogonal]
  rintro g ⟨cf,⟨p,⟨hp,hΔ⟩,rfl⟩,rfl⟩
  have hh:=hf p
  rw [angularLaplacian_apply,harmonic_rotation_eigenvalue hp hΔ] at hh
  simp only [map_smul,inner_smul_right] at hh
  have hz:(eigenvalue l-2*lam)*inner ℝ f (toL2 (sphereEval p))=0 := by
    dsimp only [eigenvalue]
    nlinarith only [hh]
  rw [real_inner_comm]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hl)

/-- Below and at the first positive spherical level only degrees zero and
one can survive; no spectral completeness premise is added. -/
theorem weak_eigenfunction_low_degrees {lam:ℝ} {f:SphereL2}
    (hf:WeakEigenfunction lam f) (_hlo:0≤lam) (hhi:lam≤1) :
    f=(harmonicProjection 0 f:SphereL2)+(harmonicProjection 1 f:SphereL2) ∧
    (lam≠0→harmonicProjection 0 f=0) ∧
    (lam≠1→harmonicProjection 1 f=0) := by
  have hz(l:ℕ)(hl:l≠0)(hl1:l≠1):harmonicProjection l f=0 := by
    apply weak_eigenfunction_projection_zero hf
    have hln:2≤l:=by omega
    have hlr:(2:ℝ)≤l:=by exact_mod_cast hln
    dsimp only [eigenvalue]
    nlinarith
  have he:(fun l:ℕ=>(harmonicProjection l f:SphereL2))=
      (fun l:ℕ=>if l=0 then (harmonicProjection 0 f:SphereL2) else 0)+
      (fun l:ℕ=>if l=1 then (harmonicProjection 1 f:SphereL2) else 0) := by
    funext l
    by_cases h0:l=0
    · subst l; simp
    by_cases h1:l=1
    · subst l; simp
    simp only [Pi.add_apply,if_neg h0,if_neg h1,hz l h0 h1,
      Submodule.coe_zero,zero_add]
  have hs:=harmonicProjections_hasSum f
  rw [he] at hs
  refine ⟨hs.unique ((hasSum_ite_eq 0 _).add (hasSum_ite_eq 1 _)),?_,?_⟩
  · intro h0
    apply weak_eigenfunction_projection_zero hf
    simpa only [eigenvalue,Nat.cast_zero,zero_mul] using
      (mul_ne_zero (by norm_num : (2:ℝ)≠0) h0).symm
  · intro h1
    apply weak_eigenfunction_projection_zero hf
    intro heq
    apply h1
    norm_num [eigenvalue] at heq
    exact heq

/-- A nonzero weak spherical mode with parameter in [0,1] has parameter
exactly zero or one. This is a proved low-spectrum exclusion. -/
theorem weak_eigenfunction_parameter_zero_or_one {lam:ℝ} {f:SphereL2}
    (hf:WeakEigenfunction lam f) (hlo:0≤lam) (hhi:lam≤1) (hne:f≠0) :
    lam=0 ∨ lam=1 := by
  by_contra hh
  push Not at hh
  obtain ⟨he,h0,h1⟩:=weak_eigenfunction_low_degrees hf hlo hhi
  apply hne
  rw [he,h0 hh.1,h1 hh.2]
  simp

end PlanarArxiv.MorseSphere
