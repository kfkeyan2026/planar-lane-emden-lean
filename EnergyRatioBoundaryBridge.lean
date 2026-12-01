import EnergyBoundaryActualSourceLimits
import NecessaryLocalSequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.LocalDefects
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace PositiveLocalSequence
variable {D : PlanarPDE.Domain}

/-- Only eventual large exponents are needed; the given sequence is retained. -/
theorem energy_eventual_source_bound (s : PositiveLocalSequence D)
    {C : ℝ} (hC : 0 < C)
    (hEu : ∀n,(2*s.p n*s.q n/(s.p n+s.q n))*
      (∫x in D.region,((s.solution n).u x)^(s.q n+1)) ≤ C)
    (hEv : ∀n,(2*s.p n*s.q n/(s.p n+s.q n))*
      (∫x in D.region,((s.solution n).v x)^(s.p n+1)) ≤ C) :
    ∀ᶠ n in atTop,
      (2*s.p n*s.q n/(s.p n+s.q n))*(∫x in D.region,
        ((s.solution n).v x)^(s.p n)) ≤ C+1 ∧
      (2*s.p n*s.q n/(s.p n+s.q n))*(∫x in D.region,
        ((s.solution n).u x)^(s.q n)) ≤ C+1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((s.p_tendsto.eventually_ge_atTop 2).and (s.q_tendsto.eventually_ge_atTop 2))
  have hshift := PlanarPDE.EnergyBoundary.actual_energy_bound_source_limits D
    (fun n=>s.p (n+N)) (fun n=>s.q (n+N))
    (fun n=>(hN (n+N) (Nat.le_add_left N n)).1)
    (fun n=>(hN (n+N) (Nat.le_add_left N n)).2)
    (s.p_tendsto.comp (tendsto_add_atTop_nat N))
    (s.q_tendsto.comp (tendsto_add_atTop_nat N))
    (fun n=>s.solution (n+N)) hC (fun n=>hEu (n+N)) (fun n=>hEv (n+N))
    1 zero_lt_one
  have hm : ∀ᶠ n in Filter.map (fun n:ℕ=>n+N) atTop,
      (2*s.p n*s.q n/(s.p n+s.q n))*(∫x in D.region,
        ((s.solution n).v x)^(s.p n)) ≤ C+1 ∧
      (2*s.p n*s.q n/(s.p n+s.q n))*(∫x in D.region,
        ((s.solution n).u x)^(s.q n)) ≤ C+1 := hshift
  simpa only [map_add_atTop_eq_nat] using hm

/-- Actual circle source estimates plus the original energy and amplitude
conditions give the unmultiplied relative averages on the same sequence. -/
theorem relative_boundary_limits_of_circle_source_bound (s : PositiveLocalSequence D)
    {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hEu : ∀n,(2*s.p n*s.q n/(s.p n+s.q n))*
      (∫x in D.region,((s.solution n).u x)^(s.q n+1)) ≤ C)
    (hEv : ∀n,(2*s.p n*s.q n/(s.p n+s.q n))*
      (∫x in D.region,((s.solution n).v x)^(s.p n+1)) ≤ C)
    (hcirc : ∀ᶠ n in atTop,
      ((∫θ in -Real.pi..Real.pi,(s.solution n).u (physicalCircle (s.ξ n) s.ρ θ))/
        (2*Real.pi)) ≤ K*(∫x in D.region,((s.solution n).v x)^(s.p n)) ∧
      ((∫θ in -Real.pi..Real.pi,(s.solution n).v (physicalCircle (s.ξ n) s.ρ θ))/
        (2*Real.pi)) ≤ K*(∫x in D.region,((s.solution n).u x)^(s.q n)))
    (hPA : Tendsto (fun n=>(2*s.p n*s.q n/(s.p n+s.q n))*s.A n) atTop atTop)
    (hPB : Tendsto (fun n=>(2*s.p n*s.q n/(s.p n+s.q n))*s.B n) atTop atTop) :
    Tendsto s.boundaryU atTop (𝓝 0) ∧ Tendsto s.boundaryV atTop (𝓝 0) := by
  let P : ℕ→ℝ := fun n=>2*s.p n*s.q n/(s.p n+s.q n)
  let wU : ℕ→ℝ := fun n=>
    (∫θ in -Real.pi..Real.pi,(s.solution n).u (physicalCircle (s.ξ n) s.ρ θ))/(2*Real.pi)
  let wV : ℕ→ℝ := fun n=>
    (∫θ in -Real.pi..Real.pi,(s.solution n).v (physicalCircle (s.ξ n) s.ρ θ))/(2*Real.pi)
  have hP n : 0 < P n := by
    dsimp [P]
    have := s.p_pos n
    have := s.q_pos n
    positivity
  have hpoint n θ : physicalCircle (s.ξ n) s.ρ θ ∈ D.region := by
    apply s.local_interior n
    rw [mem_closedBall,dist_eq_norm,physicalCircle_radius _ s.ρ_pos.le θ]
  have hu0 n : 0 ≤ wU n := by
    apply div_nonneg _ (by positivity)
    exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      (fun θ _=>(s.solution n).positive_u _ (hpoint n θ) |>.le)
  have hv0 n : 0 ≤ wV n := by
    apply div_nonneg _ (by positivity)
    exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      (fun θ _=>(s.solution n).positive_v _ (hpoint n θ) |>.le)
  have hbud := s.energy_eventual_source_bound hC hEu hEv
  have hbounds : ∀ᶠ n in atTop,
      wU n ≤ (K*(C+1))/P n ∧ wV n ≤ (K*(C+1))/P n := by
    filter_upwards [hcirc,hbud] with n hc hb
    constructor
    · apply hc.1.trans
      have hs : (∫x in D.region,((s.solution n).v x)^(s.p n)) ≤ (C+1)/P n :=
        (le_div_iff₀ (hP n)).mpr (by simpa only [P,mul_comm] using hb.1)
      have hh := mul_le_mul_of_nonneg_left hs hK
      simpa only [mul_div_assoc] using hh
    · apply hc.2.trans
      have hs : (∫x in D.region,((s.solution n).u x)^(s.q n)) ≤ (C+1)/P n :=
        (le_div_iff₀ (hP n)).mpr (by simpa only [P,mul_comm] using hb.2)
      have hh := mul_le_mul_of_nonneg_left hs hK
      simpa only [mul_div_assoc] using hh
  exact ⟨PlanarPDE.EnergyBoundary.relative_average_tendsto_zero s.A_pos
      (Filter.Eventually.of_forall hu0) (hbounds.mono fun _ h=>h.1) hPA,
    PlanarPDE.EnergyBoundary.relative_average_tendsto_zero s.B_pos
      (Filter.Eventually.of_forall hv0) (hbounds.mono fun _ h=>h.2) hPB⟩

end PositiveLocalSequence
end RadialPower.LocalDefects
