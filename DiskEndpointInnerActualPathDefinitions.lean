import DiskEndpointInnerOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner.ActualPath
local notation "E" => PlanarPDE.Plane

def scale {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) : ℝ :=
  Real.sqrt (S.u 0/(q*(S.v 0)^p))
def tau {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) : ℝ :=
  p*(S.u 0)^(q+1)/(q*(S.v 0)^(p+1))
def normalizedU {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) (x:E) : ℝ :=
  q*(S.u (scale S • x)/S.u 0-1)
def normalizedV {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) (x:E) : ℝ :=
  p*(S.v (scale S • x)/S.v 0-1)
def density {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) (x:E) : ℝ :=
  if scale S*‖x‖ < 1 then (scale S)^2*(S.u (scale S • x))^q/
    (∫y in PlanarPDE.unitDisk.region,(S.u y)^q) else 0
def ray (r:ℝ) : E := r • EuclideanSpace.single (0:Fin 2) (1:ℝ)
def massB {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) : ℝ :=
  ∫r in (0:ℝ)..1,r*(S.u (ray r))^q
def source {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) (r:ℝ) : ℝ :=
  if scale S*r < 1 then powerSource q (normalizedU S (ray r)) else 0
def J {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) : ℝ :=
  ∫r in Ioi (0:ℝ),r*source S r
def c2Distance {p q σ:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q)
    (b:EndpointRadial.Solution σ) (x:E) : ℝ :=
  |normalizedU S x-b.z ‖x‖|+|normalizedV S x-b.w ‖x‖|+
    ‖fderiv ℝ (normalizedU S) x-fderiv ℝ (fun y:E=>b.z ‖y‖) x‖+
    ‖fderiv ℝ (normalizedV S) x-fderiv ℝ (fun y:E=>b.w ‖y‖) x‖+
    ‖fderiv ℝ (fderiv ℝ (normalizedU S)) x-fderiv ℝ (fderiv ℝ (fun y:E=>b.z ‖y‖)) x‖+
    ‖fderiv ℝ (fderiv ℝ (normalizedV S)) x-fderiv ℝ (fderiv ℝ (fun y:E=>b.w ‖y‖)) x‖
def gaussianDistance {p q:ℝ} (S:PlanarPDE.Solution PlanarPDE.unitDisk p q) (x:E) : ℝ :=
  |normalizedU S x-(-‖x‖^2/4)|+|normalizedV S x|+
    ‖fderiv ℝ (normalizedU S) x-fderiv ℝ (fun y:E=>-‖y‖^2/4) x‖+
    ‖fderiv ℝ (normalizedV S) x‖+
    ‖fderiv ℝ (fderiv ℝ (normalizedU S)) x-fderiv ℝ (fderiv ℝ (fun y:E=>-‖y‖^2/4)) x‖+
    ‖fderiv ℝ (fderiv ℝ (normalizedV S)) x‖

theorem ray_norm {r:ℝ} (hr:0 ≤ r) : ‖ray r‖=r := by
  simp only [ray,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,PiLp.norm_single,
    norm_one,mul_one]

theorem centers_eq (z:Exponents)
    (S:PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z)) :
    S.u 0=centerM z ∧ S.v 0=centerN z :=
  ⟨(actual_central_profile_identity z.2.1 z.2.2 S).1,
    (actual_central_profile_identity z.2.1 z.2.2 S).2.1⟩

theorem coordinates_eq (z:Exponents)
    (S:PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z)) :
    scale S=centralScale z ∧ tau S=centralTau z ∧
    normalizedU S=physicalZ z S ∧ normalizedV S=physicalW z S ∧
    density S=physicalDensity z S := by
  have hs : scale S=centralScale z := by
    dsimp only [scale,centralScale]
    rw [(centers_eq z S).1,(centers_eq z S).2]
  refine ⟨hs,?_,?_,?_,?_⟩
  · dsimp only [tau]
    rw [(centers_eq z S).1,(centers_eq z S).2,centralTau_original_formula]
  · funext x
    simp only [normalizedU,physicalZ,hs]
  · funext x
    simp only [normalizedV,physicalW,hs]
  · funext x
    simp only [density,physicalDensity,hs]

theorem massB_eq (z:Exponents)
    (S:PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z)) :
    massB S=physicalMassB z := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
  have hx : ray r∈closure PlanarPDE.unitDisk.region := by
    rw [PlanarPDE.unitDisk_closure,Metric.mem_closedBall,dist_zero_right,ray_norm hr.1]
    exact hr.2
  have hh := (PlanarPDE.DiskAllPositive.actual_solution_eq_selected z.2.1 z.2.2 S _ hx).1
  have hh' : S.u (ray r)=selectedProfileU z r := by
    simpa only [selectedSolution,selectedPlaneU,ray_norm hr.1] using hh
  change r*(S.u (ray r))^(exponentQ z)=r*(selectedProfileU z r)^(exponentQ z)
  rw [hh']

theorem source_eq (z:Exponents)
    (S:PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    {r:ℝ} (hr:0 ≤ r) : source S r=powerSource (exponentQ z) (centralZ z r) := by
  rw [source,(coordinates_eq z S).1,(coordinates_eq z S).2.2.1]
  by_cases hx : centralScale z*r < 1
  · rw [if_pos hx]
    have hh := (actual_central_profile_identity z.2.1 z.2.2 S).2.2 (ray r)
      (by simpa only [ray_norm hr] using hx.le)
    have hu : physicalZ z S (ray r)=centralZ z r := by
      convert! hh.1 using 1
      rw [ray_norm hr]
    rw [hu]
  · rw [if_neg hx]
    exact ((actual_sources_zero_tail z r
      ((div_le_iff₀ (centralScale_pos z)).mpr
        (by simpa only [mul_comm] using le_of_not_gt hx))).2).symm

theorem J_eq (z:Exponents)
    (S:PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z)) : J S=centralJ z := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change r*source S r=r*powerSource (exponentQ z) (centralZ z r)
  rw [source_eq z S hr.le]

theorem distances_eq (z:Exponents)
    (S:PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    {σ:ℝ} (b:EndpointRadial.Solution σ) (x:E) :
    c2Distance S b x=physicalC2Distance z S b x ∧
    gaussianDistance S x=gaussianC2Distance z S x := by
  simp only [c2Distance,gaussianDistance,physicalC2Distance,gaussianC2Distance,
    (coordinates_eq z S).2.2.1,(coordinates_eq z S).2.2.2.1,and_self]

theorem weighted_moments_eq (z:Exponents)
    (S:PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    {δ R:ℝ} (hδ:0 ≤ δ) (hR:0 ≤ R) :
    (∫r in 0..δ,radialSourceWeight r*source S r)/J S=
      (∫r in 0..δ,radialSourceWeight r*powerSource (exponentQ z) (centralZ z r))/centralJ z ∧
    (∫r in Ioi R,radialSourceWeight r*source S r)/J S=
      (∫r in Ioi R,radialSourceWeight r*powerSource (exponentQ z) (centralZ z r))/centralJ z := by
  rw [J_eq z S]
  constructor
  · congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hδ] at hr
    change radialSourceWeight r*source S r=radialSourceWeight r*powerSource (exponentQ z) (centralZ z r)
    rw [source_eq z S hr.1]
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change radialSourceWeight r*source S r=radialSourceWeight r*powerSource (exponentQ z) (centralZ z r)
    rw [source_eq z S (hR.trans hr.le)]

end DiskEndpointInner.ActualPath
