import PaperSphereWeakSpectrum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics MvPolynomial

/-- Weak angular derivative, defined by genuine integration by parts against
polynomial restrictions, in the actual sphere L2 space. -/
def WeakRotation (i j:Fin 3) (f g:SphereL2) : Prop :=
  ∀p:Poly,inner ℝ g (toL2 (sphereEval p))=
    -inner ℝ f (toL2 (sphereEval (rotation i j p)))

theorem harmonic_projection_parseval (f:SphereL2) :
    HasSum (fun l:ℕ=>‖harmonicProjection l f‖^2) (‖f‖^2) := by
  have hh:=lp.hasSum_inner (𝕜:=ℝ)
    (harmonicHilbertSum.linearIsometryEquiv f) (harmonicHilbertSum.linearIsometryEquiv f)
  simpa only [real_inner_self_eq_norm_sq,harmonicHilbertSum_coefficient,
    LinearIsometryEquiv.norm_map] using hh

theorem harmonic_projection_inner {l:ℕ} {v:SphereL2} (hv:v∈harmonicL2 l) (f:SphereL2) :
    inner ℝ (harmonicProjection l f:SphereL2) v=inner ℝ f v := by
  exact (harmonicL2 l).inner_orthogonalProjectionOnto_eq_of_mem_right ⟨v,hv⟩ f

theorem harmonic_projection_polynomial (l:ℕ) (f:SphereL2) :
    ∃p:Poly,p.IsHomogeneous l ∧laplacian p=0 ∧
      toL2 (sphereEval p)=(harmonicProjection l f:SphereL2) := by
  obtain ⟨cf,⟨p,hp,rfl⟩,he⟩:=(harmonicProjection l f).property
  exact ⟨p,hp.1,hp.2,he⟩

/-- Weak angular differentiation commutes with the actual finite harmonic
projection; this identifies its energy, rather than postulating a spectral norm. -/
theorem weak_rotation_projection {i j:Fin 3} (hij:i≠j) {f g:SphereL2}
    (h:WeakRotation i j f g) {l:ℕ} {p:Poly}
    (hp:p.IsHomogeneous l) (hΔ:laplacian p=0)
    (he:toL2 (sphereEval p)=(harmonicProjection l f:SphereL2)) :
    (harmonicProjection l g:SphereL2)=toL2 (sphereEval (rotation i j p)) := by
  have hmem:toL2 (sphereEval (rotation i j p))∈harmonicL2 l:=
    ⟨sphereEval (rotation i j p),⟨rotation i j p,rotation_harmonic hp hΔ i j,rfl⟩,rfl⟩
  have hh:∀v∈harmonicL2 l,
      inner ℝ ((harmonicProjection l g:SphereL2)-toL2 (sphereEval (rotation i j p))) v=0:=by
    rintro v ⟨cf,⟨q,hq,rfl⟩,rfl⟩
    change inner ℝ ((harmonicProjection l g:SphereL2)-toL2 (sphereEval (rotation i j p)))
      (toL2 (sphereEval q))=0
    rw [inner_sub_left,harmonic_projection_inner (by exact ⟨sphereEval q,⟨q,hq,rfl⟩,rfl⟩),
      h q,rotation_skew_adjoint i j hij p q,he]
    rw [harmonic_projection_inner (by
      exact ⟨sphereEval (rotation i j q),⟨rotation i j q,rotation_harmonic hq.1 hq.2 i j,rfl⟩,rfl⟩)]
    exact sub_self _
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  exact hh _ ((harmonicL2 l).sub_mem (harmonicProjection l g).property hmem)

/-- Parseval for the three actual weak rotations yields the genuine angular
Dirichlet energy as a convergent harmonic sum. -/
theorem weak_rotation_energy {f g01 g02 g12:SphereL2}
    (h01:WeakRotation 0 1 f g01) (h02:WeakRotation 0 2 f g02)
    (h12:WeakRotation 1 2 f g12) :
    HasSum (fun l:ℕ=>eigenvalue l*‖harmonicProjection l f‖^2)
      (‖g01‖^2+‖g02‖^2+‖g12‖^2) := by
  have hh:=((harmonic_projection_parseval g01).add
    (harmonic_projection_parseval g02)).add (harmonic_projection_parseval g12)
  convert! hh using 1
  funext l
  obtain ⟨p,hp,hΔ,he⟩:=harmonic_projection_polynomial l f
  have he01:=weak_rotation_projection (by decide : (0:Fin 3)≠1) h01 hp hΔ he
  have he02:=weak_rotation_projection (by decide : (0:Fin 3)≠2) h02 hp hΔ he
  have he12:=weak_rotation_projection (by decide : (1:Fin 3)≠2) h12 hp hΔ he
  have hn:∀v:harmonicL2 l,‖v‖=‖(v:SphereL2)‖:=fun _=>rfl
  simp only [hn,he01,he02,he.symm]
  rw [he12]
  exact (rotational_energy hp hΔ).symm

/-- Removing the true constant and coordinate harmonic spaces gives the
spectral gap six on the sphere, for all actual weak H1 fields. -/
theorem weak_rotation_gap {f g01 g02 g12:SphereL2}
    (h01:WeakRotation 0 1 f g01) (h02:WeakRotation 0 2 f g02)
    (h12:WeakRotation 1 2 f g12)
    (h0:harmonicProjection 0 f=0) (h1:harmonicProjection 1 f=0) :
    6*‖f‖^2≤‖g01‖^2+‖g02‖^2+‖g12‖^2 ∧
    (2/3:ℝ)*(‖g01‖^2+‖g02‖^2+‖g12‖^2)≤
      ‖g01‖^2+‖g02‖^2+‖g12‖^2-2*‖f‖^2 := by
  have hlow:(fun l:ℕ=>6*‖harmonicProjection l f‖^2)≤
      (fun l:ℕ=>eigenvalue l*‖harmonicProjection l f‖^2):=by
    intro l
    by_cases hz:l=0
    · subst l; simp [h0]
    by_cases ho:l=1
    · subst l; simp [h1]
    have hl:(2:ℝ)≤l:=by exact_mod_cast (show 2≤l by omega)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp only [eigenvalue]
    nlinarith
  have hh:=hasSum_le hlow ((harmonic_projection_parseval f).mul_left 6)
    (weak_rotation_energy h01 h02 h12)
  exact ⟨hh,by linarith⟩

end PlanarArxiv.MorseSphere
