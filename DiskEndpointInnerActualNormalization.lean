import DiskEndpointInnerScaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

def centralZ (z : Exponents) (r : ℝ) : ℝ :=
  -exponentQ z+(exponentQ z/centerM z)*selectedProfileU z (centralScale z*r)
def centralW (z : Exponents) (r : ℝ) : ℝ :=
  -exponentP z+(exponentP z/centerN z)*selectedProfileV z (centralScale z*r)

/-- The actual canonical disk fields in the paper's central normalization
solve the genuine global positive-part system. -/
def actualNormalizedSolution (z : Exponents) :
    PowerSolution (exponentP z) (exponentQ z) (centralTau z) := by
  have hM := (centers_pos z).1
  have hN := (centers_pos z).2
  have hp : 0 < exponentP z := zero_lt_one.trans z.2.1
  have hq : 0 < exponentQ z := zero_lt_one.trans z.2.2
  have hNp : 0 < (centerN z)^(exponentP z) := Real.rpow_pos_of_pos hN _
  have hMq : 0 < (centerM z)^(exponentQ z) := Real.rpow_pos_of_pos hM _
  refine { z := centralZ z
           w := centralW z
           dz := fun r => (exponentQ z/centerM z)*centralScale z*selectedSlopeU z (centralScale z*r)
           dw := fun r => (exponentP z/centerN z)*centralScale z*selectedSlopeV z (centralScale z*r)
           equation_z := ?_
           equation_w := ?_
           initial_z := ?_
           initial_w := ?_
           initial_dz := ?_
           initial_dw := ?_ }
  · apply ((regular_scale (selected_equations z).1 (exponentQ z/centerM z)
      (centralScale_pos z)).const_add (-exponentQ z)).congr_source
    intro r _
    change -powerSource (exponentP z) (-exponentP z+(exponentP z/centerN z)*
      selectedProfileV z (centralScale z*r)) = _
    rw [powerSource_normalized hp hN,(selected_sources_global z (centralScale z*r)).1,
      centralScale_sq]
    field_simp
  · apply ((regular_scale (selected_equations z).2 (exponentP z/centerN z)
      (centralScale_pos z)).const_add (-exponentP z)).congr_source
    intro r _
    change -(centralTau z*powerSource (exponentQ z) (-exponentQ z+(exponentQ z/centerM z)*
      selectedProfileU z (centralScale z*r))) = _
    rw [powerSource_normalized hq hM,(selected_sources_global z (centralScale z*r)).2,
      centralTau]
    field_simp
  · change -exponentQ z+(exponentQ z/centerM z)*selectedProfileU z (centralScale z*0)=0
    rw [mul_zero]
    change -exponentQ z+(exponentQ z/centerM z)*centerM z=0
    rw [div_mul_cancel₀ _ hM.ne',neg_add_cancel]
  · change -exponentP z+(exponentP z/centerN z)*selectedProfileV z (centralScale z*0)=0
    rw [mul_zero]
    change -exponentP z+(exponentP z/centerN z)*centerN z=0
    rw [div_mul_cancel₀ _ hN.ne',neg_add_cancel]
  · simp only [mul_zero,(selected_initial_slopes z).1]
  · simp only [mul_zero,(selected_initial_slopes z).2]

/-- Every original positive solution has exactly these central profiles
throughout its expanding physical disk, with the same center values. -/
theorem actual_central_profile_identity {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk p q) :
    let z : Exponents := ⟨(p,q),hp,hq⟩;
    S.u 0 = centerM z ∧ S.v 0 = centerN z ∧
    ∀x : PlanarPDE.Plane,centralScale z*‖x‖ ≤ 1 →
      q*(S.u (centralScale z • x)/S.u 0-1) = centralZ z ‖x‖ ∧
      p*(S.v (centralScale z • x)/S.v 0-1) = centralW z ‖x‖ := by
  intro z
  have heq := PlanarPDE.DiskAllPositive.actual_solution_eq_selected hp hq S
  have hzero : (0:PlanarPDE.Plane) ∈ closure PlanarPDE.unitDisk.region := by
    rw [PlanarPDE.unitDisk_closure]
    simp
  have hM : S.u 0 = centerM z := by
    simpa only [selectedSolution,selectedPlaneU,norm_zero,centerM] using (heq 0 hzero).1
  have hN : S.v 0 = centerN z := by
    simpa only [selectedSolution,selectedPlaneV,norm_zero,centerN] using (heq 0 hzero).2
  refine ⟨hM,hN,?_⟩
  intro x hx
  have hn : ‖centralScale z • x‖ = centralScale z*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (centralScale_pos z)]
  have hxc : centralScale z • x ∈ closure PlanarPDE.unitDisk.region := by
    simpa only [PlanarPDE.unitDisk_closure,Metric.mem_closedBall,dist_zero_right,hn] using hx
  rw [(heq _ hxc).1,(heq _ hxc).2,hM,hN]
  change q*(selectedProfileU z ‖centralScale z • x‖/centerM z-1)=centralZ z ‖x‖ ∧
    p*(selectedProfileV z ‖centralScale z • x‖/centerN z-1)=centralW z ‖x‖
  rw [hn]
  dsimp only [centralZ,centralW,exponentP,exponentQ,z]
  constructor <;> ring

end DiskEndpointInner
