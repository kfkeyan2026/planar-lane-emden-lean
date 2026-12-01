import PaperRobinMinimumAttained

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Every prescribed subsequence of every actual least-energy path admits
one common concentrating further subsequence whose point is a global Robin
minimum. Its normalized Green and source conclusions are retained together. -/
theorem least_energy_robin_minimum_subsequence (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ → ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n)) (hleast : ∀ n, IsLeastEnergy (Z n))
    (j : ℕ → ℕ) (hj : StrictMono j) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ hp : ∀ n, 2 ≤ p (j (k n)), ∃ hq : ∀ n, 2 ≤ q (j (k n)),
      ∃ a : closure D.region, (a : Plane) ∈ D.region ∧
        SinglePeakConclusion D hg (fun n => p (j (k n))) (fun n => q (j (k n)))
          (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
          (fun n => Z (j (k n))) atomMass a ∧
        IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a) := by
  have hEt := least_energy_scaled_tendsto D hg hconn p q hpt hqt Z hleast
  have hL : atomMass < 16*Real.pi*Real.exp 1 := by
    unfold atomMass
    nlinarith [Real.pi_pos,Real.exp_pos 1]
  obtain ⟨_K,_hKc,hKD,hbase⟩ := single_peak_original_extraction D hg
  obtain ⟨k,hk,hp,hq,a,ha,hC⟩ := hbase p q hpt hqt Z atomMass hEt hL j hj
  refine ⟨k,hk,hp,hq,a,hKD ha,hC,?_⟩
  exact least_energy_single_peak_robin_minimum D hg hconn a (hKD ha)
    (fun n => p (j (k n))) (fun n => q (j (k n))) hp hq
    (hpt.comp (hj.comp hk).tendsto_atTop) (hqt.comp (hj.comp hk).tendsto_atTop)
    (fun n => Z (j (k n))) (fun n => hleast (j (k n))) hC

end PlanarArxiv.Concentration
