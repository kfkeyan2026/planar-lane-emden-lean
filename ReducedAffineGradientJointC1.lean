import ReducedRadialGradientJointC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem affine_spatial_gradient_joint_contDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (_hU : IsOpen U)
    (f : X→E→ℝ) (hf : ∀t∈U,Differentiable ℝ (f t))
    (hg : ContDiffOn ℝ 1 (fun z:X×E=>fderiv ℝ (f z.1) z.2) (U×ˢ univ))
    (a b : X→ℝ) (c : X→E) (d : ℝ)
    (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ 1 b U)
    (hc : ContDiffOn ℝ 1 c U) :
    ContDiffOn ℝ 1 (fun z:X×E=>fderiv ℝ
      (fun y:E=>a z.1*(d+f z.1 (b z.1 • (y-c z.1)))) z.2) (U×ˢ univ) := by
  have ht : MapsTo (Prod.fst : X×E→X) (U×ˢ (univ:Set E)) U := fun _ h=>h.1
  have hap := ha.comp contDiffOn_fst ht
  have hbp := hb.comp contDiffOn_fst ht
  have hcp := hc.comp contDiffOn_fst ht
  let L : X×E→E→L[ℝ]E := fun z=>b z.1 • ContinuousLinearMap.id ℝ E
  have hL : ContDiffOn ℝ 1 L (U×ˢ univ) := hbp.smul contDiffOn_const
  have hmap : ContDiffOn ℝ 1 (fun z:X×E=>(z.1,b z.1 • (z.2-c z.1))) (U×ˢ univ) :=
    contDiffOn_fst.prodMk (hbp.smul (contDiffOn_snd.sub hcp))
  have hcomp := hg.comp hmap (fun _ h=>⟨h.1,mem_univ _⟩)
  have hG := hap.smul (hcomp.clm_comp hL)
  apply hG.congr
  rintro ⟨t,x⟩ ⟨ht,_⟩
  have hY : HasFDerivAt (fun y:E=>b t • (y-c t))
      (b t • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).sub_const (c t)).const_smul (b t)
  have hd := ((((hf t ht _).hasFDerivAt.comp x hY).const_add d).const_mul (a t)).fderiv
  exact hd

end RadialPower.ReducedC1

