import PaperMorseDisjointCutoffs

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped Topology ENNReal InnerProductSpace BigOperators
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE
local notation "E" => PlanarPDE.Plane

/-- Cutoff vectors retain their exact Rayleigh form at every fixed spectral
threshold; this will separate the amplitude eigenvalues from the near-one modes. -/
theorem scalar_cutoff_rayleigh (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p)
    (η:E→ℝ) (hη:ContDiff ℝ 1 η) (hηc:HasCompactSupport η)
    (hηs:tsupport η⊆D.region):
    ∃s:Energy D.isOpen,
      (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) s:E→ℝ)
        =ᵐ[volume.restrict D.region](fun x=>η x*Z.u x) ∧
      (fun x=>(s:Lp E 2 (volume.restrict D.region)) x)=ᵐ[volume.restrict D.region]
        smoothGradField (fun x=>η x*Z.u x) ∧
      ∀R:ℝ,inner ℝ (((R • (1:Energy D.isOpen→L[ℝ]Energy D.isOpen))-weightU D Z hp) s) s=
        R*(∫x in D.region,(Z.u x)^2*‖smoothGradField η x‖^2)-
        (p-R)*(∫x in D.region,η x^2*(Z.u x)^(p+1)):=by
  obtain ⟨s,hv,hg,hQ⟩:=scalar_cutoff_energy D hp Z η hη hηc hηs
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  have hw:(∫x in D.region,(Z.u x)^(p-1)*(j s x)^2)=
      ∫x in D.region,η x^2*(Z.u x)^(p+1):=by
    apply integral_congr_ae
    filter_upwards[hv,ae_restrict_mem D.isOpen.measurableSet] with x hx hxΩ
    rw[hx]
    have hr:(Z.u x)^(p-1)*(Z.u x)^2=(Z.u x)^(p+1):=by
      rw[←Real.rpow_natCast,←Real.rpow_add (Z.positive_u x hxΩ)]
      congr 1
      ring
    calc
      _=η x^2*((Z.u x)^(p-1)*(Z.u x)^2):=by ring
      _=_:=by rw[hr]
  have hpot:inner ℝ (weightU D Z hp s) s=
      p*(∫x in D.region,η x^2*(Z.u x)^(p+1)):=by
    have he:=physicalQ_eq_schur D Z hp hp s
    rw[scalar_schur_operator D hp Z] at he
    simp only[sub_apply,one_apply_eq_self,inner_sub_left,real_inner_self_eq_norm_sq] at he
    rw[symmetric_physicalQ_scalar D hp Z] at he
    change ‖s‖^2-p*(∫x in D.region,(Z.u x)^(p-1)*(j s x)^2)=
      ‖s‖^2-inner ℝ (weightU D Z hp s) s at he
    rw[hw] at he
    linarith
  have hn:‖s‖^2=(∫x in D.region,(Z.u x)^2*‖smoothGradField η x‖^2)+
      (∫x in D.region,η x^2*(Z.u x)^(p+1)):=by
    rw[symmetric_physicalQ_scalar D hp Z] at hQ
    change ‖s‖^2-p*(∫x in D.region,(Z.u x)^(p-1)*(j s x)^2)=_ at hQ
    rw[hw] at hQ
    linarith
  refine ⟨s,hv,hg,?_⟩
  intro R
  simp only[sub_apply,smul_apply,one_apply_eq_self,inner_sub_left,inner_smul_left,
    RCLike.conj_to_real,real_inner_self_eq_norm_sq]
  rw[hpot,hn]
  ring

/-- Localized vectors at disjoint physical cores are also orthogonal for
every shifted scalar Rayleigh form, not just the threshold-one Hessian. -/
theorem disjoint_cutoff_rayleigh_pairing (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p)
    (η ζ:E→ℝ) (hsep:Disjoint (tsupport η) (tsupport ζ))
    (g k:Energy D.isOpen)
    (hgv:(valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) g:E→ℝ)
      =ᵐ[volume.restrict D.region](fun x=>η x*Z.u x))
    (hkv:(valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) k:E→ℝ)
      =ᵐ[volume.restrict D.region](fun x=>ζ x*Z.u x))
    (hgg:(fun x=>(g:Lp E 2 (volume.restrict D.region)) x)=ᵐ[volume.restrict D.region]
      smoothGradField (fun x=>η x*Z.u x))
    (hkg:(fun x=>(k:Lp E 2 (volume.restrict D.region)) x)=ᵐ[volume.restrict D.region]
      smoothGradField (fun x=>ζ x*Z.u x)) (R:ℝ):
    inner ℝ (((R • (1:Energy D.isOpen→L[ℝ]Energy D.isOpen))-weightU D Z hp) g) k=0:=by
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
  have hq:=disjoint_cutoff_schur_pairing D hp Z η ζ hsep g k hgv hkv hgg hkg
  rw[scalar_schur_operator D hp Z] at hq
  simp only[sub_apply,one_apply_eq_self,inner_sub_left,hkin,zero_sub] at hq
  simp only[sub_apply,smul_apply,one_apply_eq_self,inner_sub_left,inner_smul_left,
    RCLike.conj_to_real,hkin,mul_zero]
  simpa only[zero_sub] using hq

end PlanarArxiv.GroundStateEnergy
