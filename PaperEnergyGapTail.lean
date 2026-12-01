import PaperEnergyGapLiminf

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

theorem shifted_source_energy_gap_liminf (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (a : closure D.region) (ha : (a:Plane)∈D.region)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (N : ℕ) (hp : ∀n,2≤p (n+N)) (hq : ∀n,2≤q (n+N))
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z (n+N)).v
      (Z (n+N)).continuous_v (Z (n+N)).positive_v (p (n+N)) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z (n+N)).u
      (Z (n+N)).continuous_u (Z (n+N)).positive_u (q (n+N)) (by linarith [hq n]))
      atTop (𝓝 (diracProba a))) :
    ∀ b∈D.region,
      ((64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b):ℝ):EReal) ≤
        liminf (fun n => (((P (p n) (q n))^2 *
          (solutionEnergy (Z n)-minimumEnergy D (p n) (q n)):ℝ):EReal)) atTop := by
  have hs : Tendsto (fun n:ℕ=>n+N) atTop atTop :=
    (show StrictMono (fun n:ℕ=>n+N) from fun _ _ h=>Nat.add_lt_add_right h N).tendsto_atTop
  intro b hb
  have hh := actual_two_point_energy_gap_liminf D hg hconn a ha
    (fun n=>p (n+N)) (fun n=>q (n+N)) hp hq (hpt.comp hs) (hqt.comp hs)
    (fun n=>Z (n+N)) (hEt.comp hs) hV hU b hb
  exact hh.trans_eq (liminf_nat_add (fun n=>(((P (p n) (q n))^2 *
    (solutionEnergy (Z n)-minimumEnergy D (p n) (q n)):ℝ):EReal)) N)

/-- The manuscript's o(P^-2) condition is used literally, including an
unrestricted finite prefix. -/
theorem scaled_gap_zero_of_littleO (p q E M : ℕ→ℝ)
    (h : Asymptotics.IsLittleO atTop (fun n=>E n-M n)
      (fun n=>(P (p n) (q n)^2)⁻¹)) :
    Tendsto (fun n=>P (p n) (q n)^2*(E n-M n)) atTop (𝓝 0) := by
  simpa only [div_inv_eq_mul,mul_comm] using h.tendsto_div_nhds_zero

theorem robin_minimum_of_scaled_gap_zero (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a : Plane} (ha : a∈D.region) (g : ℕ→ℝ) (hg0 : Tendsto g atTop (𝓝 0))
    (h : ∀b∈D.region,
      ((64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b):ℝ):EReal) ≤
        liminf (fun n=>(g n:EReal)) atTop) :
    IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a) := by
  apply robin_isLeast_of_zero_gap D hg ha
  intro b hb
  have hh := h b hb
  rw [(EReal.tendsto_coe.mpr hg0).liminf_eq] at hh
  exact hh

end PlanarArxiv.Concentration
