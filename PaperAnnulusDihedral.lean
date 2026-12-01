import PaperAnnulusPolygonSigns

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped BigOperators Topology ComplexConjugate
namespace PlanarArxiv.AnnularGreen
local notation "E" => PlanarPDE.Plane
private abbrev J:=Complex.orthonormalBasisOneI.repr

def axialReflection:E≃ₗᵢ[ℝ]E:=(J.symm.trans Complex.conjLIE).trans J

theorem polygonDirection_zero {k:ℕ} [NeZero k]:polygonDirection (0:Fin k)=J 1:=by
  simp [polygonDirection,AddChar.map_zero_eq_one]

theorem reflected_polygon_direction {k:ℕ} [NeZero k] (i:Fin k):
    axialReflection (polygonDirection i)=polygonDirection (-i):=by
  unfold axialReflection polygonDirection
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,Complex.conjLIE_apply,
    map_neg,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact congrArg J (Circle.coe_inv_eq_conj (ZMod.toCircle (ZMod.finEquiv k i))).symm

theorem reflection_fixed {x:E} (h:axialReflection x=x):x=x 0 • J 1:=by
  have he:=congrArg J.symm h
  change J.symm (J (conj (J.symm x)))=J.symm x at he
  rw [J.symm_apply_apply] at he
  have hi:=congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  have hz:(J.symm x).im=0:=by linarith
  apply J.symm.injective
  rw [map_smul,J.symm_apply_apply]
  apply Complex.ext
  · simp
  · simpa using hz

/-- The fixed vector configurations of a regular polygon under its
labelled dihedral stabilizer have one scalar degree of freedom. -/
theorem polygon_vectors_radial {k:ℕ} [NeZero k] (s:ℝ) (v:Fin k→E)
    (h:∀(e:E≃ₗᵢ[ℝ]E) (σ:Equiv.Perm (Fin k)),(∀j,polygon s j=e (polygon s (σ j)))→
      ∀j,v j=e (v (σ j))):
    ∀j,v j=(v 0) 0 • polygonDirection j:=by
  let negPerm:Equiv.Perm (Fin k):=Equiv.neg (Fin k)
  have hn (j:Fin k):polygon s j=axialReflection (polygon s (negPerm j)):=by
    change s • _=axialReflection (s • polygonDirection (-j))
    rw [map_smul,reflected_polygon_direction,neg_neg]
  have h₀:v 0=(v 0) 0 • polygonDirection (0:Fin k):=by
    rw [polygonDirection_zero]
    apply reflection_fixed
    simpa [negPerm] using (h axialReflection negPerm hn 0).symm
  intro j
  let σ:Equiv.Perm (Fin k):=(Equiv.addLeft j).symm
  have hrot (i:Fin k):polygon s i=polygonRotation j (polygon s (σ i)):=by
    rw [polygon_translate]
    exact congrArg (polygon s) (show i=(Equiv.addLeft j) (σ i) from ((Equiv.addLeft j).apply_symm_apply i).symm)
  have hval:=h (polygonRotation j) σ hrot j
  have hsj:σ j=0:=by simp [σ]
  rw [hsj,h₀,map_smul] at hval
  have hd:=polygon_translate 1 j (0:Fin k)
  simp only [polygon,one_smul,add_zero] at hd
  rw [hd] at hval
  simpa only [polygonDirection_zero,Complex.orthonormalBasisOneI_repr_apply,Complex.one_re,PiLp.smul_apply,
    smul_eq_mul,mul_one] using hval

end PlanarArxiv.AnnularGreen
