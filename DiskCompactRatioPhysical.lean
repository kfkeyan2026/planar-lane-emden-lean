import DiskCompactRatioBoundary
import ProjectionPhysicalCell
import ProjectionAmplitudes
import DiskDirichletComplete

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.DiskCompactRatio
open ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Exact centered matching constructs a genuine positive classical solution
on the unit disk, using the original finite profiles and exact amplitudes. -/
theorem centered_matching_solution {p q s L : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hs : -q < s) (a : PowerSolution p q s)
    (hmatchU : q + tailC a - massA a * L = 0)
    (hmatchV : p + tailD a - massB a * L = 0) :
    ∃ S : PlanarPDE.Solution PlanarPDE.unitDisk p q,
      S.u = (fun x : Plane => (amplitudeU p q L / q) * (q + a.u (Real.exp L * ‖x‖))) ∧
      S.v = (fun x : Plane => (amplitudeV p q L / p) * (p + a.v (Real.exp L * ‖x‖))) ∧
      ContDiff ℝ 2 S.u ∧ ContDiff ℝ 2 S.v ∧
      RadialOnDisk S.u ∧ RadialOnDisk S.v ∧
      S.u 0 = amplitudeU p q L * (1 + s / q) ∧ S.v 0 = amplitudeV p q L ∧
      ∀ other : PlanarPDE.Solution PlanarPDE.unitDisk p q,
        RadialOnDisk other.u → RadialOnDisk other.v →
        ∀ x ∈ closure PlanarPDE.unitDisk.region,
          S.u x = other.u x ∧ S.v x = other.v x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  let A := amplitudeU p q L
  let B := amplitudeV p q L
  let U := fun x : Plane => (A/q) * (q + a.u (Real.exp L * ‖x‖))
  let V := fun x : Plane => (B/p) * (p + a.v (Real.exp L * ‖x‖))
  obtain ⟨hA,hB,hbalU,hbalV⟩ := actual_amplitude_balances hp hq L
  have he := actual_physical_cell_equations a hp hq hA hB (Real.exp_pos (-L)) 0 hbalU hbalV
  simp only [sub_zero,Real.exp_neg,inv_inv] at he
  change ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧ ∀ x : Plane,
    -Laplacian.laplacian U x = (max (V x) 0)^p ∧
    -Laplacian.laplacian V x = (max (U x) 0)^q at he
  have hb := centered_matching_exact_boundary hp0 hq0 hs a hmatchU hmatchV
  have hpos (x : Plane) (hx : x ∈ PlanarPDE.unitDisk.region) : 0 < U x ∧ 0 < V x := by
    have hx1 : ‖x‖ < 1 := by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx
    have hr : Real.exp L * ‖x‖ ∈ Ico 0 (Real.exp L) :=
      ⟨mul_nonneg (Real.exp_pos L).le (norm_nonneg _), by nlinarith [Real.exp_pos L]⟩
    have h := hb.2.2.2.1 _ hr
    exact ⟨mul_pos (div_pos hA hq0) (by linarith [h.1]),
      mul_pos (div_pos hB hp0) (by linarith [h.2])⟩
  have hboundary (x : Plane) (hx : x ∈ frontier PlanarPDE.unitDisk.region) : U x = 0 ∧ V x = 0 := by
    have hx1 : ‖x‖ = 1 := by simpa only [PlanarPDE.unitDisk_frontier,Metric.mem_sphere,dist_zero_right] using hx
    simp only [U,V,hx1,mul_one,hb.1,hb.2.1,add_neg_cancel,mul_zero,and_self]
  let S : PlanarPDE.Solution PlanarPDE.unitDisk p q := {
    u := U
    v := V
    continuous_u := he.1.continuous.continuousOn
    continuous_v := he.2.1.continuous.continuousOn
    smooth_u := fun _ _ => he.1.contDiffAt
    smooth_v := fun _ _ => he.2.1.contDiffAt
    positive_u := fun x hx => (hpos x hx).1
    positive_v := fun x hx => (hpos x hx).2
    boundary_u := fun x hx => (hboundary x hx).1
    boundary_v := fun x hx => (hboundary x hx).2
    equation_u := fun x hx => by
      simpa only [max_eq_left (hpos x hx).2.le] using (he.2.2 x).1
    equation_v := fun x hx => by
      simpa only [max_eq_left (hpos x hx).1.le] using (he.2.2 x).2 }
  have hru : RadialOnDisk S.u := fun x y _ _ h => by change U x = U y; dsimp [U]; rw [h]
  have hrv : RadialOnDisk S.v := fun x y _ _ h => by change V x = V y; dsimp [V]; rw [h]
  refine ⟨S,rfl,rfl,he.1,he.2.1,hru,hrv,?_,?_,?_⟩
  · change (A/q)*(q+a.u (Real.exp L*‖(0:Plane)‖)) = A*(1+s/q)
    simp only [norm_zero,mul_zero,a.initial_u]
    field_simp
  · change (B/p)*(p+a.v (Real.exp L*‖(0:Plane)‖)) = B
    simp only [norm_zero,mul_zero,a.initial_v,add_zero,div_mul_cancel₀ _ hp0.ne']
  · intro other hu hv
    exact DiskRadialFamily.disk_classical_radial_uniqueness S other hp hq hru hrv hu hv

end RadialPower.DiskCompactRatio
