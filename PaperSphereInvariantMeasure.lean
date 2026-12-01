import PaperSphereH1Index

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics MvPolynomial

/-- A continuous functional annihilating the true angular Laplacian is
determined by its value on constants. This uses the actual dense harmonic
polynomial spaces, not an assumed spectral expansion. -/
theorem angular_invariant_functional_unique
    (I J:C(Sphere,ℝ)→L[ℝ]ℝ)
    (hI:∀p:Poly,I (sphereEval (angularLaplacian p))=0)
    (hJ:∀p:Poly,J (sphereEval (angularLaplacian p))=0)
    (h1:I 1=J 1) : I=J := by
  have hsub:(⨆l:ℕ,harmonicSpace l)≤LinearMap.ker (I-J).toLinearMap:=by
    apply iSup_le
    intro l f hf
    change I f-J f=0
    by_cases hl:l=0
    · subst l
      obtain ⟨c,rfl⟩:=harmonicSpace_zero_constant f hf
      simp only [map_smul,h1,sub_self]
    obtain ⟨p,⟨hp,hΔ⟩,rfl⟩:=hf
    have hi:=hI p
    have hj:=hJ p
    rw [angularLaplacian_apply,harmonic_rotation_eigenvalue hp hΔ] at hi hj
    simp only [map_smul,smul_eq_mul] at hi hj
    have hc:-((l:ℝ)*((l:ℝ)+1))≠0:=by
      have hp':(0:ℝ)<l:=by exact_mod_cast (Nat.pos_of_ne_zero hl)
      exact neg_ne_zero.mpr (mul_ne_zero hp'.ne' (by linarith))
    change I (sphereEval p)-J (sphereEval p)=0
    rw [(mul_eq_zero.mp hi).resolve_left hc,(mul_eq_zero.mp hj).resolve_left hc]
    ring
  have hh:(⨆l:ℕ,harmonicSpace l).topologicalClosure≤LinearMap.ker (I-J).toLinearMap:=
    Submodule.topologicalClosure_minimal _ hsub (I-J).isClosed_ker
  rw [spherical_harmonics_dense] at hh
  ext f
  have hf:=hh (show f∈(⊤:Submodule ℝ C(Sphere,ℝ)) from trivial)
  exact sub_eq_zero.mp hf

theorem sphereIntegral_angular_laplacian (p:Poly) :
    sphereIntegral (sphereEval (angularLaplacian p))=0 := by
  simp only [angularLaplacian_apply,map_add]
  rw [sphereIntegral_rotation 0 1 (by decide),
    sphereIntegral_rotation 0 2 (by decide),sphereIntegral_rotation 1 2 (by decide)]
  ring

def sphereMeasureIntegral (μ:Measure Sphere) [IsFiniteMeasure μ] : C(Sphere,ℝ)→L[ℝ]ℝ :=
  (innerSL ℝ (ContinuousMap.toLp 2 μ ℝ (1:C(Sphere,ℝ)))).comp
    (ContinuousMap.toLp 2 μ ℝ)

theorem sphereMeasureIntegral_apply (μ:Measure Sphere) [IsFiniteMeasure μ]
    (f:C(Sphere,ℝ)) : sphereMeasureIntegral μ f=∫x,f x ∂μ := by
  change inner ℝ (ContinuousMap.toLp 2 μ ℝ 1) (ContinuousMap.toLp 2 μ ℝ f)=_
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  simp

/-- Finite Borel measures with the same mass and vanishing nonconstant
angular harmonic moments coincide. This will identify the actual planar
stereographic pushforward without postulating a surface Jacobian formula. -/
theorem sphere_measure_eq_of_angular_invariant
    (μ ν:Measure Sphere) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ:∀p:Poly,∫x,sphereEval (angularLaplacian p) x ∂μ=0)
    (hν:∀p:Poly,∫x,sphereEval (angularLaplacian p) x ∂ν=0)
    (hm:μ.real univ=ν.real univ) : μ=ν := by
  have hI:=angular_invariant_functional_unique (sphereMeasureIntegral μ) (sphereMeasureIntegral ν)
    (fun p=>(sphereMeasureIntegral_apply μ _).trans (hμ p))
    (fun p=>(sphereMeasureIntegral_apply ν _).trans (hν p)) (by
      simp only [sphereMeasureIntegral_apply,ContinuousMap.one_apply,integral_const,
        smul_eq_mul,mul_one,hm])
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hh:=congrArg (fun L:C(Sphere,ℝ)→L[ℝ]ℝ=>L f.toContinuousMap) hI
  simpa only [sphereMeasureIntegral_apply,BoundedContinuousFunction.coe_toContinuousMap] using hh

end PlanarArxiv.MorseSphere
