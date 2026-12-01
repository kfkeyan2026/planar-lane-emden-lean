import PaperGroundStateWeightedSystem
import PaperCoupledWeakRepresentatives

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionWeak

/-- The value map is faithful on the actual gradient completion. -/
theorem valueMap_zero_of_ae_zero (D:Domain) (g:Energy D.isOpen)
    (hz:valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) g
      =ᵐ[volume.restrict D.region]0):g=0:=by
  let μ:=volume.restrict D.region
  obtain ⟨hw,_,he⟩:=valueMap_spec (by norm_num) D.isOpen
    (D.compact.isBounded.subset subset_closure) g
  let hw0:MemW1pWitness 2 (fun _:PlanarPDE.Plane=>(0:ℝ)) D.region:=
    {memLp:=by simp
     weakGrad:=fun _=>0
     weakGrad_component_memLp:=fun _=>by simp
     isWeakGrad:=by intro i φ hφ hc hs; simp}
  have hgrad:hw.weakGrad=ᵐ[μ]fun _=>0:=
    (hw.ofAeEq hz).ae_eq D.isOpen hw0
  apply Subtype.ext
  change (g:Lp PlanarPDE.Plane 2 μ)=0
  rw[←he]
  apply Lp.ext
  filter_upwards [hw.weakGrad_memLp.coeFn_toLp,hgrad,Lp.coeFn_zero PlanarPDE.Plane 2 μ] with x hx hg h0
  exact hx.trans (hg.trans h0.symm)

/-- A squared bounded real multiplier gives the actual weighted Poisson
form under the energy inclusion, with no hidden regularity premise. -/
theorem square_weight_poisson (D:Domain) (b:PlanarPDE.Plane→ℝ)
    (hb:MemLp b ∞ (volume.restrict D.region)) (g:Energy D.isOpen):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let S:=(mulL2 (volume.restrict D.region) b hb).comp j
    IsH01Poisson D.region (fun x=>b x^2*j g x) (j (S.adjoint (S g))):=by
  let μ:=volume.restrict D.region
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let M:=mulL2 μ b hb
  let S:=M.comp j
  change IsH01Poisson D.region (fun x=>b x^2*j g x) (j (S.adjoint (S g)))
  have he:S.adjoint (S g)=j.adjoint (M (M (j g))):=by
    dsimp only[S]
    rw[adjoint_comp,mulL2_adjoint]
    rfl
  rw[he]
  apply Construction.poisson_source_congr_ae
    (valueMap_adjoint_poisson D.isOpen (D.compact.isBounded.subset subset_closure) (M (M (j g))))
  filter_upwards [mulL2_ae μ b hb (M (j g)),mulL2_ae μ b hb (j g)] with x hx hy
  change M (M (j g)) x=_
  change M (M (j g)) x=b x*M (j g) x at hx
  change M (j g) x=b x*j g x at hy
  rw[hx,hy]
  ring

end PlanarArxiv.GroundStateEnergy
