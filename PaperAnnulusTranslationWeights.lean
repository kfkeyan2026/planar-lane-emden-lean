import PaperAnnulusPoissonSymmetry
import LinearTestingWeightIntegrals

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology BigOperators RealInnerProductSpace
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness RadialPower.ProjectedLinear RadialShooting
local notation "E" => PlanarPDE.Plane

def translationVector (χ:ℝ→ℝ) (δ:ℝ) (ξ x:E):E:=
  WithLp.toLp 2 (fun j=>translationTestingWeight χ δ ξ j x)

theorem translationVector_radial (χ:ℝ→ℝ) (δ:ℝ) (ξ x:E):
    let y:=δ⁻¹ • (x-ξ)
    translationVector χ δ ξ x=(χ ‖x-ξ‖ * δ⁻¹^2 * Real.exp (equalProfile ‖y‖) / (8+‖y‖^2)) • y:=by
  intro y
  ext j
  change _*_*_*(_ / _)=(_*_*_ / _)*y j
  dsimp only [y]
  ring

theorem translationVector_isometry (χ:ℝ→ℝ) (δ:ℝ) (ξ x:E) (e:E≃ₗᵢ[ℝ]E):
    translationVector χ δ (e ξ) (e x)=e (translationVector χ δ ξ x):=by
  rw [translationVector_radial,translationVector_radial]
  simp only [←e.map_sub,←e.map_smul,e.norm_map]

def multiplierVector {N:ℕ} (c:Fin N×Fin 2→ℝ) (i:Fin N):E:=WithLp.toLp 2 (fun j=>c (i,j))

def pullMultipliers {N:ℕ} (e:E≃ₗᵢ[ℝ]E) (σ:Equiv.Perm (Fin N)) (c:Fin N×Fin 2→ℝ)
    (ij:Fin N×Fin 2):ℝ:=(e.symm (multiplierVector c (σ.symm ij.1))) ij.2

theorem multiplier_source_isometry {N:ℕ} (χ:ℝ→ℝ) (δ:Fin N→ℝ) (ξ:Fin N→E)
    (e:E≃ₗᵢ[ℝ]E) (σ:Equiv.Perm (Fin N)) (c:Fin N×Fin 2→ℝ) (x:E):
    (∑ij,pullMultipliers e σ c ij*translationTestingWeight χ (δ ij.1) (ξ ij.1) ij.2 x)=
      ∑ij,c ij*translationTestingWeight χ (δ (σ ij.1)) (e (ξ (σ ij.1))) ij.2 (e x):=by
  simp only [Fintype.sum_prod_type]
  rw [←Equiv.sum_comp σ (fun i=>∑j,pullMultipliers e σ c (i,j)*translationTestingWeight χ (δ i) (ξ i) j x)]
  apply Finset.sum_congr rfl
  intro i _
  have ht:=translationVector_isometry χ (δ (σ i)) (ξ (σ i)) x e
  have hi:=e.inner_map_map (e.symm (multiplierVector c i)) (translationVector χ (δ (σ i)) (ξ (σ i)) x)
  rw [e.apply_symm_apply,←ht] at hi
  simpa only [pullMultipliers,σ.symm_apply_apply,PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,
    star_trivial,mul_comm,multiplierVector,translationVector,WithLp.ofLp_toLp] using hi.symm

theorem vector_moment_iff (D:Domain) (χ:ℝ→ℝ) (hχ:Continuous χ) (δ:ℝ) (ξ:E)
    (f:E→ℝ) (hf:ContinuousOn f (closure D.region)):
    (∫x in D.region,f x • translationVector χ δ ξ x)=0 ↔
      ∀j,(∫x in D.region,translationTestingWeight χ δ ξ j x*f x)=0:=by
  let F:=fun x=>f x • translationVector χ δ ξ x
  have hvec:Continuous (translationVector χ δ ξ):=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun j=>translationTestingWeight_continuous hχ δ ξ j))
  have hInt:IntegrableOn F D.region:=((hf.smul hvec.continuousOn).integrableOn_compact D.compact).mono_set subset_closure
  have hproj (j:Fin 2):(∫x in D.region,translationTestingWeight χ δ ξ j x*f x)=
      (∫x in D.region,F x) j:=by
    have h:=(EuclideanSpace.proj j:E→L[ℝ]ℝ).integral_comp_comm hInt
    change (∫x in D.region,f x*translationTestingWeight χ δ ξ j x)=(∫x in D.region,F x) j at h
    simpa only [mul_comm] using h
  constructor
  · intro he j
    rw [hproj,show (∫x in D.region,F x)=0 from he]
    rfl
  · intro he
    ext j
    exact (hproj j).symm.trans (he j)

theorem pullback_moment_zero (D:Domain) (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region)
    (χ:ℝ→ℝ) (hχ:Continuous χ) (δ:ℝ) (ξ:E) (f:E→ℝ) (hf:ContinuousOn f (closure D.region))
    (hz:∀j,(∫x in D.region,translationTestingWeight χ δ (e ξ) j x*f x)=0):
    ∀j,(∫x in D.region,translationTestingWeight χ δ ξ j x*f (e x))=0:=by
  apply (vector_moment_iff D χ hχ δ ξ (f∘e) (hf.comp e.continuous.continuousOn (symmetry_closure_maps e he))).mp
  apply e.injective
  rw [map_zero]
  have ht:=(symmetry_preserves_domain e he).integral_comp e.toHomeomorph.measurableEmbedding
    (fun x=>f x • translationVector χ δ (e ξ) x)
  have hzero:=(vector_moment_iff D χ hχ δ (e ξ) f hf).mpr hz
  rw [hzero] at ht
  simp only [translationVector_isometry,←e.map_smul] at ht
  exact (e.toLinearIsometry.integral_comp_comm (fun x=>f (e x) • translationVector χ δ ξ x)).symm.trans ht

end PlanarArxiv.AnnularGreen
