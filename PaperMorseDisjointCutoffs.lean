import PaperMorseCutoffIdentity
import PaperMorseFiniteDirections

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped Topology ENNReal InnerProductSpace BigOperators
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE ProjectedSchur
local notation "E" => PlanarPDE.Plane

theorem scalar_schur_operator (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p):
    groundStateSchur D Z hp hp=1-weightU D Z hp:=by
  have hf:=equal_exponent_factors D hp Z
  have hw:weightV D Z hp=weightU D Z hp:=by unfold weightV weightU;rw[←hf]
  unfold groundStateSchur
  rw[hw,sub_self,smul_zero]
  simp only[schur,mul_zero,add_zero]
  congr 1
  module

/-- Disjoint physical cutoff supports give exact energy-form orthogonality,
including the actual weighted potential term. -/
theorem disjoint_cutoff_schur_pairing (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p)
    (η ζ:E→ℝ) (hsep:Disjoint (tsupport η) (tsupport ζ))
    (g k:Energy D.isOpen)
    (hgv:(valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) g:E→ℝ)
      =ᵐ[volume.restrict D.region](fun x=>η x*Z.u x))
    (hkv:(valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) k:E→ℝ)
      =ᵐ[volume.restrict D.region](fun x=>ζ x*Z.u x))
    (hgg:(fun x=>(g:Lp E 2 (volume.restrict D.region)) x)=ᵐ[volume.restrict D.region]
      smoothGradField (fun x=>η x*Z.u x))
    (hkg:(fun x=>(k:Lp E 2 (volume.restrict D.region)) x)=ᵐ[volume.restrict D.region]
      smoothGradField (fun x=>ζ x*Z.u x)):
    inner ℝ (groundStateSchur D Z hp hp g) k=0:=by
  have hfg:Disjoint (tsupport (fun x=>η x*Z.u x)) (tsupport (fun x=>ζ x*Z.u x)):=
    hsep.mono tsupport_mul_subset_left tsupport_mul_subset_left
  have hkin:inner ℝ g k=0:=by
    change inner ℝ (g:Lp E 2 (volume.restrict D.region)) (k:Lp E 2 (volume.restrict D.region))=0
    rw[L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards[hgg,hkg] with x hx hy
    rw[hx,hy]
    by_cases hi:x∈tsupport (fun y=>η y*Z.u y)
    · have hj:x∉tsupport (fun y=>ζ y*Z.u y):=fun hj=>Set.disjoint_left.mp hfg hi hj
      simp [smoothGradField,fderiv_of_notMem_tsupport ℝ hj,PiLp.inner_apply]
    · simp [smoothGradField,fderiv_of_notMem_tsupport ℝ hi,PiLp.inner_apply]
  obtain ⟨_,hpair⟩:=energy_poisson_pairing D (weightU D Z hp g) k _ (weightU_poisson D Z hp g)
  have hpot:inner ℝ (weightU D Z hp g) k=0:=by
    rw[hpair]
    apply integral_eq_zero_of_ae
    filter_upwards[hgv,hkv] with x hx hy
    rw[hx,hy]
    by_cases hi:x∈tsupport η
    · have hj:x∉tsupport ζ:=fun hj=>Set.disjoint_left.mp hsep hi hj
      simp only[image_eq_zero_of_notMem_tsupport hj,zero_mul,mul_zero,Pi.zero_apply]
    · simp only[image_eq_zero_of_notMem_tsupport hi,zero_mul,mul_zero,Pi.zero_apply]
  rw[scalar_schur_operator D hp Z,sub_apply,one_apply_eq_self,inner_sub_left,hkin,hpot,sub_self]

/-- Strictly negative localized scalar tests at disjoint cores give an
actual N-dimensional negative H01 subspace of the original Schur form. -/
theorem scalar_cutoff_negative_dimension (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p)
    {N:ℕ} (η:Fin N→E→ℝ) (hη:∀i,ContDiff ℝ 1 (η i))
    (hηc:∀i,HasCompactSupport (η i)) (hηs:∀i,tsupport (η i)⊆D.region)
    (hsep:∀i j,i≠j→Disjoint (tsupport (η i)) (tsupport (η j)))
    (hneg:∀i,(∫x in D.region,(Z.u x)^2*‖smoothGradField (η i) x‖^2)-
      (p-1)*(∫x in D.region,η i x^2*(Z.u x)^(p+1))<0):
    N∈PaperRelativeIndex.negativeDimensions (physicalQ D Z hp hp):=by
  classical
  choose g hgv hgg hgQ using fun i=>scalar_cutoff_energy D hp Z (η i) (hη i) (hηc i) (hηs i)
  have hn:∀i,inner ℝ (groundStateSchur D Z hp hp (g i)) (g i)<0:=by
    intro i
    rw[←physicalQ_eq_schur,hgQ i]
    exact hneg i
  have ho:∀i j,i≠j→inner ℝ (groundStateSchur D Z hp hp (g i)) (g j)=0:=by
    intro i j hij
    exact disjoint_cutoff_schur_pairing D hp Z (η i) (η j) (hsep i j hij)
      (g i) (g j) (hgv i) (hgv j) (hgg i) (hgg j)
  have hh:=MorseDirections.negative_dimension_of_orthogonal_family (groundStateSchur D Z hp hp) g hn ho
  have he:physicalQ D Z hp hp=fun x=>inner ℝ (groundStateSchur D Z hp hp x) x:=
    funext (physicalQ_eq_schur D Z hp hp)
  rwa[he]

end PlanarArxiv.GroundStateEnergy
