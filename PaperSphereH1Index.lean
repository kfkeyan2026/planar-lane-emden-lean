import PaperSphereWeakEnergy
import PaperRelativeIndex

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics MvPolynomial PaperRelativeIndex

theorem weak_rotation_zero (i j:Fin 3) : WeakRotation i j 0 0 := by
  intro p
  simp

theorem weak_rotation_add {i j:Fin 3} {f g f' g':SphereL2}
    (h:WeakRotation i j f g) (h':WeakRotation i j f' g') :
    WeakRotation i j (f+f') (g+g') := by
  intro p
  simp only [inner_add_left,h p,h' p]
  ring

theorem weak_rotation_smul {i j:Fin 3} {f g:SphereL2}
    (h:WeakRotation i j f g) (c:ℝ) : WeakRotation i j (c • f) (c • g) := by
  intro p
  simp only [inner_smul_left,RCLike.conj_to_real,h p]
  ring

/-- The genuine weak angular H1 graph. Its derivative coordinates are tied
to the value by integration by parts, not freely chosen spectral coefficients. -/
def weakH1 : Submodule ℝ (SphereL2×(Fin 3→SphereL2)) where
  carrier:={z | WeakRotation 0 1 z.1 (z.2 0) ∧WeakRotation 0 2 z.1 (z.2 1) ∧
    WeakRotation 1 2 z.1 (z.2 2)}
  zero_mem':=⟨weak_rotation_zero 0 1,weak_rotation_zero 0 2,weak_rotation_zero 1 2⟩
  add_mem' hx hy:=⟨weak_rotation_add hx.1 hy.1,weak_rotation_add hx.2.1 hy.2.1,
    weak_rotation_add hx.2.2 hy.2.2⟩
  smul_mem' c _x hx:=⟨weak_rotation_smul hx.1 c,weak_rotation_smul hx.2.1 c,
    weak_rotation_smul hx.2.2 c⟩

def sphereQ (z:weakH1) : ℝ :=
  ‖z.val.2 0‖^2+‖z.val.2 1‖^2+‖z.val.2 2‖^2-2*‖z.val.1‖^2

/-- The only possibly negative part of the actual angular form is the
constant projection. -/
theorem sphereQ_constant_lower (z:weakH1) :
    -2*‖harmonicProjection 0 z.val.1‖^2 ≤ sphereQ z := by
  have hlo:∀l:ℕ,2*‖harmonicProjection l z.val.1‖^2≤
      eigenvalue l*‖harmonicProjection l z.val.1‖^2+
        (if l=0 then 2*‖harmonicProjection 0 z.val.1‖^2 else 0):=by
    intro l
    by_cases hz:l=0
    · subst l; simp [eigenvalue]
    rw [if_neg hz,add_zero]
    have hl:(1:ℝ)≤l:=by exact_mod_cast (show 1≤l by omega)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp only [eigenvalue]
    nlinarith
  have hh:=hasSum_le hlo ((harmonic_projection_parseval z.val.1).mul_left 2)
    ((weak_rotation_energy z.property.1 z.property.2.1 z.property.2.2).add (hasSum_ite_eq 0 _))
  dsimp only [sphereQ]
  linarith

theorem harmonic_zero_eq_span :
    harmonicL2 0=Submodule.span ℝ {(toL2 (1:C(Sphere,ℝ)))} := by
  apply le_antisymm
  · rintro f ⟨cf,hcf,rfl⟩
    obtain ⟨c,rfl⟩:=harmonicSpace_zero_constant cf hcf
    rw [map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro f hf
    have he:f=toL2 (1:C(Sphere,ℝ)):=by simpa only [mem_singleton_iff] using hf
    rw [he]
    refine ⟨1,?_,rfl⟩
    refine ⟨1,⟨isHomogeneous_one (Fin 3) ℝ,?_⟩,?_⟩
    · simp [laplacian_apply]
    · exact map_one sphereEval

theorem sphere_constant_nonzero : (1:C(Sphere,ℝ))≠0 := by
  let x:Sphere:=⟨EuclideanSpace.single 0 1,by
    simp only [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]⟩
  intro h
  have hh:(1:ℝ)=0:=congrArg (fun f:C(Sphere,ℝ)=>f x) h
  exact one_ne_zero hh

theorem harmonic_zero_finrank : Module.finrank ℝ (harmonicL2 0)=1 := by
  rw [harmonic_zero_eq_span]
  apply finrank_span_singleton
  intro h
  have hh:(1:C(Sphere,ℝ))=0:=toL2_injective (by simpa only [map_zero] using h)
  exact sphere_constant_nonzero hh

/-- The genuine weak spherical Dirichlet form minus twice the L2 norm has
negative index exactly one, independently of any physical blow-up argument. -/
theorem sphereQ_negative_index_one : IsGreatest (negativeDimensions sphereQ) 1 := by
  let T:weakH1→ₗ[ℝ]harmonicL2 0:=
    (harmonicProjection 0).toLinearMap.comp ((LinearMap.fst ℝ SphereL2 (Fin 3→SphereL2)).comp weakH1.subtype)
  have hupper:∀d∈negativeDimensions sphereQ,d≤1:=by
    intro d hd
    have hh:=negativeDimensions_subset_of_le sphereQ (fun v:harmonicL2 0=>-2*‖v‖^2) T
      (by simp) sphereQ_constant_lower hd
    obtain ⟨V,_hV,rfl⟩:=hh
    simpa only [harmonic_zero_finrank] using Submodule.finrank_le V
  have hconst:∀i j:Fin 3,i≠j→WeakRotation i j (toL2 (1:C(Sphere,ℝ))) 0:=by
    intro i j hij p
    simp only [inner_zero_left]
    have hh:=sphereIntegral_rotation i j hij p
    change inner ℝ (toL2 1) (toL2 (sphereEval (rotation i j p)))=0 at hh
    rw [hh,neg_zero]
  let e:weakH1:=⟨(toL2 1,0),hconst 0 1 (by decide),hconst 0 2 (by decide),hconst 1 2 (by decide)⟩
  have he:e≠0:=by
    intro he
    have hh:toL2 (1:C(Sphere,ℝ))=0:=congrArg (fun z:weakH1=>z.val.1) he
    exact sphere_constant_nonzero (toL2_injective (by simpa only [map_zero] using hh))
  refine ⟨⟨Submodule.span ℝ {e},?_,finrank_span_singleton he⟩,hupper⟩
  intro z hz hz0
  obtain ⟨c,rfl⟩:=(Submodule.mem_span_singleton.mp hz)
  have hc:c≠0:=by intro hc; exact hz0 (by rw [hc,zero_smul])
  have hcn:0<‖c • toL2 (1:C(Sphere,ℝ))‖^2:=by
    apply sq_pos_of_pos (norm_pos_iff.mpr ?_)
    exact smul_ne_zero hc (fun h=>sphere_constant_nonzero (toL2_injective (by simpa only [map_zero] using h)))
  change ‖c • (0:SphereL2)‖^2+‖c • (0:SphereL2)‖^2+‖c • (0:SphereL2)‖^2-
    2*‖c • toL2 (1:C(Sphere,ℝ))‖^2<0
  simp only [smul_zero,norm_zero]
  linarith

end PlanarArxiv.MorseSphere
