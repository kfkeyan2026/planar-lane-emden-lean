import ReducedAffineGradientJointC1
import TransportMatchedCellJointC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching
open ProjectionCell Geometric ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual cells have joint C1 spatial gradients, including their
centres. This is obtained by integrating the true C1 radial source. -/
theorem actual_matched_cell_gradient_joint_contDiffOn
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) :
    ∃P:ℝ,1<P ∧ ∀p≥P,∀κ∈Icc k₀ k₁,∀hp:1<p,∀hq:1<κ*p,∀N:ℕ,
    ∀U:Set (Fin N→E),IsOpen U→∀z:(Fin N→E)→Fin N→ℝ×ℝ,
    ContDiffOn ℝ 1 z U→(∀ξ∈U,∀j,physicalMatchingS p κ z j ξ∈Icc l u)→
    ∀j:Fin N,
    ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>
      fderiv ℝ (matchedCellU p κ hp hq w.1 (z w.1) j) w.2) (U×ˢ univ) ∧
    ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>
      fderiv ℝ (matchedCellV p κ hp hq w.1 (z w.1) j) w.2) (U×ˢ univ) := by
  obtain ⟨P,hP,hprof⟩:=hJ.uniform_joint_C1_profile hk₀
  refine ⟨P,hP,?_⟩
  intro p hpP κ hκ hp hq N U hU z hz hs j
  let L:=physicalMatchingL p κ z j
  let S:=physicalMatchingS p κ z j
  let a : ∀ξ:Fin N→E,PowerSolution p (κ*p) (S ξ) :=
    fun ξ=>globalPowerSolution p (κ*p) (S ξ) hp hq
  have hL:ContDiffOn ℝ 1 L U:=contDiffOn_const.add (((contDiff_apply ℝ (ℝ×ℝ) j).comp_contDiffOn hz).fst)
  have hS:ContDiffOn ℝ 1 S U:=contDiffOn_const.add (((contDiff_apply ℝ (ℝ×ℝ) j).comp_contDiffOn hz).snd.div_const p)
  have hu:ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>(a w.1).u ‖w.2‖) (U×ˢ univ) := by
    intro w hw
    have hSp:=((hS w.1 hw.1).contDiffAt (hU.mem_nhds hw.1)).comp w contDiffAt_fst
    exact (((hprof p hpP κ hκ (S w.1) (hs w.1 hw.1 j)
      (fun σ=>globalPowerSolution p (κ*p) σ hp hq) w.2).comp w
      (hSp.prodMk contDiffAt_snd)).fst).contDiffWithinAt
  have hv:ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>(a w.1).v ‖w.2‖) (U×ˢ univ) := by
    intro w hw
    have hSp:=((hS w.1 hw.1).contDiffAt (hU.mem_nhds hw.1)).comp w contDiffAt_fst
    exact (((hprof p hpP κ hκ (S w.1) (hs w.1 hw.1 j)
      (fun σ=>globalPowerSolution p (κ*p) σ hp hq) w.2).comp w
      (hSp.prodMk contDiffAt_snd)).snd).contDiffWithinAt
  have hgu:=radial_gradient_family_joint_contDiffOn hU
    (fun ξ=>(a ξ).u) (fun ξ=>(a ξ).du) (fun ξ r=>-powerSource p ((a ξ).v r))
    (fun ξ _=>(a ξ).equation_u) (fun ξ _=>(a ξ).initial_du)
    (((powerSource_argument_contDiff 1 (zero_lt_one.trans hp) (by simpa using hp)).comp_contDiffOn hv).neg)
  have hgv:=radial_gradient_family_joint_contDiffOn hU
    (fun ξ=>(a ξ).v) (fun ξ=>(a ξ).dv) (fun ξ r=>-powerSource (κ*p) ((a ξ).u r))
    (fun ξ _=>(a ξ).equation_v) (fun ξ _=>(a ξ).initial_dv)
    (((powerSource_argument_contDiff 1 (zero_lt_one.trans hq) (by simpa using hq)).comp_contDiffOn hu).neg)
  have hau:ContDiffOn ℝ 1 (fun ξ=>amplitudeU p (κ*p) (L ξ)/(κ*p)) U:=by
    unfold amplitudeU
    fun_prop
  have hav:ContDiffOn ℝ 1 (fun ξ=>amplitudeV p (κ*p) (L ξ)/p) U:=by
    unfold amplitudeV
    fun_prop
  have hdu (ξ:Fin N→E) (_hξ:ξ∈U):Differentiable ℝ (fun y:E=>(a ξ).u ‖y‖):=
    ((a ξ).equation_u.radial_contDiff_two_of_source_C1 (a ξ).initial_du
      (actual_power_planar_source_C1 (a ξ) hp hq).1).differentiable (by norm_num)
  have hdv (ξ:Fin N→E) (_hξ:ξ∈U):Differentiable ℝ (fun y:E=>(a ξ).v ‖y‖):=
    ((a ξ).equation_v.radial_contDiff_two_of_source_C1 (a ξ).initial_dv
      (actual_power_planar_source_C1 (a ξ) hp hq).2).differentiable (by norm_num)
  have hcu:=affine_spatial_gradient_joint_contDiffOn hU _ hdu hgu _ _
    (fun ξ=>ξ j) (κ*p) hau hL.exp (contDiff_apply ℝ E j).contDiffOn
  have hcv:=affine_spatial_gradient_joint_contDiffOn hU _ hdv hgv _ _
    (fun ξ=>ξ j) p hav hL.exp (contDiff_apply ℝ E j).contDiffOn
  constructor
  · convert hcu using 1
    ext w : 1
    congr 1
    funext y
    simp only [matchedCellU,matchedProfile,Real.exp_neg,inv_inv,L,S,a,
      physicalMatchingL,physicalMatchingS,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  · convert hcv using 1
    ext w : 1
    congr 1
    funext y
    simp only [matchedCellV,matchedProfile,Real.exp_neg,inv_inv,L,S,a,
      physicalMatchingL,physicalMatchingS,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

end RadialPower.Matching


