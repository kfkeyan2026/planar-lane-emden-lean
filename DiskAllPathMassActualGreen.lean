import DiskAllPathMassGreenScaling
import DiskAllPathMassMeasures

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.DiskAllPath
open OwnMassGreen NormalizedBoundary RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

def diskCenteredGreen (x : Plane) : ℝ := Real.log (1/‖x‖)/(2*Real.pi)

theorem disk_centered_green_eq {x : Plane} (hx : x∈closure unitDisk.region) :
    canonicalGreen unitDisk.isOpen (unitDisk.compact.isBounded.subset subset_closure)
      disk_C4_graph (x,0)=diskCenteredGreen x := by
  rw [RadialPower.Matching.canonical_matching_green_eq unitDisk.isOpen
    (unitDisk.compact.isBounded.subset subset_closure) disk_C4_graph
    (by change dist (0:Plane) 0 < 1; simp)]
  unfold greenFunction diskCenteredGreen
  rw [RadialPower.DiskCompactRatio.disk_regular_part_center_zero disk_C4_graph x hx]
  simp only [sub_zero]

theorem disk_centered_green_derivative {x : Plane} (hx : x∈closure unitDisk.region) :
    canonicalSpatialDerivative unitDisk.isOpen (unitDisk.compact.isBounded.subset subset_closure)
      disk_C4_graph (x,0)=fderivWithin ℝ diskCenteredGreen (closure unitDisk.region) x := by
  exact fderivWithin_congr' (fun _ hy=>disk_centered_green_eq hy) hx

theorem disk_centered_green_contDiffAt {x : Plane} (hx : x≠0) :
    ContDiffAt ℝ 1 diskCenteredGreen x := by
  have he : diskCenteredGreen=logarithmicFundamental := by
    funext y
    simp only [diskCenteredGreen,logarithmicFundamental,one_div,Real.log_inv]
  rw [he]
  exact logarithmicFundamental_contDiffAt hx

/-- A literal paired C1 error: both derivatives are taken on the physical
closed disk, so boundary values are genuine within derivatives. -/
def diskGreenC1Error (P CU CV : ℝ) (u v : Plane→ℝ) (x : Plane) : ℝ :=
  |P*u x-CU*diskCenteredGreen x|+
  ‖fderivWithin ℝ (fun y=>P*u y-CU*diskCenteredGreen y) (closure unitDisk.region) x‖+
  |P*v x-CV*diskCenteredGreen x|+
  ‖fderivWithin ℝ (fun y=>P*v y-CV*diskCenteredGreen y) (closure unitDisk.region) x‖

/-- The actual disk path supplies its own-mass convergence internally.
Only the original PDE and p,q tending to infinity occur as inputs. -/
theorem actual_disk_varying_green (p q : ℕ→ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀n,Solution unitDisk (p n) (q n)) :
    (∀ᶠn in atTop,ContDiffOn ℝ 1 (S n).u (closure unitDisk.region) ∧
      ContDiffOn ℝ 1 (S n).v (closure unitDisk.region)) ∧
    ∀K : Set Plane,IsCompact K → K⊆closure unitDisk.region → (0:Plane)∉K →
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      diskGreenC1Error (2*p n*q n/(p n+q n))
        (8*Real.pi*Real.exp (1/(1+q n/p n)))
        (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))) (S n).u (S n).v x < ε := by
  have hposp : ∀ᶠn in atTop,0<p n := hp.eventually (eventually_gt_atTop 0)
  have hposq : ∀ᶠn in atTop,0<q n := hq.eventually (eventually_gt_atTop 0)
  have hown := original_all_path_own_mass_green unitDisk disk_C4_graph p q hp hq S
    (actual_disk_energy_limit p q hp hq S) diskOrigin
    (actual_disk_energy_concentration_germ p q hp hq S)
    (by change dist (0:Plane) 0 < 1; simp)
  have hreg : ∀ᶠn in atTop,ContDiffOn ℝ 1 (S n).u (closure unitDisk.region) ∧
      ContDiffOn ℝ 1 (S n).v (closure unitDisk.region) := by
    filter_upwards [hown.closed_regular,hposp,hposq] with n hn hpn hqn
    have hα := (domain_positive_power_integral_pos unitDisk (S n).continuous_v (S n).positive_v hpn).ne'
    have hβ := (domain_positive_power_integral_pos unitDisk (S n).continuous_u (S n).positive_u hqn).ne'
    constructor
    · convert! hn.1.mul (contDiffOn_const (c:=(∫x in unitDisk.region,(S n).v x^(p n)))) using 1
      funext y
      field_simp
    · convert! hn.2.mul (contDiffOn_const (c:=(∫x in unitDisk.region,(S n).u x^(q n)))) using 1
      funext y
      field_simp
  have hbound : ∀ᶠn in atTop,
      |8*Real.pi*Real.exp (1/(1+q n/p n))|≤8*Real.pi*Real.exp 1 ∧
      |8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))|≤8*Real.pi*Real.exp 1 := by
    filter_upwards [hposp,hposq] with n hpn hqn
    exact reference_source_coefficients_bound (div_nonneg hqn.le hpn.le)
  have hm := actual_disk_source_mass_errors p q hp hq S
  have hc := own_mass_green_varying_compact unitDisk disk_C4_graph p q
    (fun n=>2*p n*q n/(p n+q n))
    (fun n=>8*Real.pi*Real.exp (1/(1+q n/p n)))
    (fun n=>8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))) S diskOrigin
    (by change dist (0:Plane) 0 < 1; simp) hown (by positivity)
    (hbound.mono fun _ h=>h.1) (hbound.mono fun _ h=>h.2) hposp hposq hm.1 hm.2
  refine ⟨hreg,?_⟩
  intro K hK hsub hzero ε hε
  filter_upwards [hc K hK hsub hzero ε hε,hreg] with n hn hr
  intro x hx
  have hxc := hsub hx
  have hxn : x≠0 := by intro he; exact hzero (he ▸ hx)
  have hud := finite_C4_uniqueDiffOn_closure unitDisk.isOpen
    (unitDisk.compact.isBounded.subset subset_closure) disk_C4_graph x hxc
  have hdG := (disk_centered_green_contDiffAt hxn).differentiableAt (by norm_num)
  have hdu := (hr.1.differentiableOn (by norm_num) x hxc).const_mul (2*p n*q n/(p n+q n))
  have hdv := (hr.2.differentiableOn (by norm_num) x hxc).const_mul (2*p n*q n/(p n+q n))
  have hderU := fderivWithin_sub hud hdu
    (hdG.differentiableWithinAt.const_mul (8*Real.pi*Real.exp (1/(1+q n/p n))))
  have hderV := fderivWithin_sub hud hdv
    (hdG.differentiableWithinAt.const_mul (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))))
  change fderivWithin ℝ (fun y=>2*p n*q n/(p n+q n)*(S n).u y-
    (8*Real.pi*Real.exp (1/(1+q n/p n)))*diskCenteredGreen y) _ _ = _ at hderU
  change fderivWithin ℝ (fun y=>2*p n*q n/(p n+q n)*(S n).v y-
    (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n)))*diskCenteredGreen y) _ _ = _ at hderV
  have hh := hn x hx
  change _ < ε at hh
  dsimp only [diskOrigin] at hh
  rw [disk_centered_green_eq hxc,disk_centered_green_derivative hxc] at hh
  unfold diskGreenC1Error
  rw [hderU,hderV]
  simpa only [fderivWithin_const_mul hud hdG.differentiableWithinAt] using hh

theorem actual_disk_closed_annulus_green (p q : ℕ→ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀n,Solution unitDisk (p n) (q n)) {ρ : ℝ} (hρ : 0<ρ) :
    ∀ε>0,∀ᶠn in atTop,∀x : Plane,ρ≤‖x‖ → ‖x‖≤1 →
      diskGreenC1Error (2*p n*q n/(p n+q n))
        (8*Real.pi*Real.exp (1/(1+q n/p n)))
        (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))) (S n).u (S n).v x < ε := by
  let K : Set Plane := Metric.closedBall 0 1 \ Metric.ball 0 ρ
  have hK : IsCompact K := (isCompact_closedBall (0:Plane) 1).inter_right Metric.isOpen_ball.isClosed_compl
  have hsub : K⊆closure unitDisk.region := by
    intro x hx
    exact unitDisk_closure ▸ hx.1
  have hz : (0:Plane)∉K := fun h=>h.2 (Metric.mem_ball_self hρ)
  intro ε hε
  filter_upwards [(actual_disk_varying_green p q hp hq S).2 K hK hsub hz ε hε] with n hn
  intro x hx hx1
  apply hn x
  exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hx1,
    by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hx⟩

end PlanarPDE.DiskAllPath



