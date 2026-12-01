import PaperCorollary29
import RobinMinimumFiniteConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual PlanarPDE.AllPathSourceRobin
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- A prescribed energy center identifies every further single-peak extraction.
The source probabilities therefore converge along the whole positive path. -/
theorem given_energy_source_probabilities (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (a : closure D.region)
    (hV : Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a))) :
    (a : Plane) ∈ D.region ∧
    Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)) ∧
    Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (by linarith [hq n]))
      atTop (𝓝 (diracProba a)) := by
  obtain ⟨K,_hKc,hKD,hbase⟩ := single_peak_original_extraction D hg
  have hthreshold : atomMass < 16*Real.pi*Real.exp 1 := by
    unfold atomMass
    nlinarith [Real.pi_pos,Real.exp_pos 1,mul_pos Real.pi_pos (Real.exp_pos 1)]
  have hLpos : 0 < atomMass := by unfold atomMass; positivity
  have hsub (j : ℕ → ℕ) (hj : StrictMono j) :
      ∃ k : ℕ → ℕ, StrictMono k ∧ (a : Plane) ∈ K ∧
        Tendsto (fun n => domainPowerClosureProbability D (Z (j (k n))).v
          (Z (j (k n))).continuous_v (Z (j (k n))).positive_v
          (p (j (k n))) (by linarith [hp (j (k n))])) atTop (𝓝 (diracProba a)) ∧
        Tendsto (fun n => domainPowerClosureProbability D (Z (j (k n))).u
          (Z (j (k n))).continuous_u (Z (j (k n))).positive_u
          (q (j (k n))) (by linarith [hq (j (k n))])) atTop (𝓝 (diracProba a)) := by
    obtain ⟨k,hk,hpk,hqk,b,hbK,hC⟩ := hbase p q hpt hqt Z atomMass hEt hthreshold j hj
    have hP (n : ℕ) : 0 < P (p (j (k n))) (q (j (k n))) := by
      unfold P
      have hp0 : 0 < p (j (k n)) := by linarith [hpk n]
      have hq0 : 0 < q (j (k n)) := by linarith [hqk n]
      positivity
    have hb := PlanarPDE.RobinMinimum.probability_tendsto_of_scaled_finite_tendsto D
      (fun n => (Z (j (k n))).v) (fun n => (Z (j (k n))).continuous_v)
      (fun n => (Z (j (k n))).positive_v)
      (fun n => p (j (k n))+1) (fun n => P (p (j (k n))) (q (j (k n))))
      (fun n => by linarith [hpk n]) hP hLpos b hC.energyV
    have he : a=b := injective_diracProba
      (tendsto_nhds_unique (hV.comp (hj.comp hk).tendsto_atTop) hb)
    subst b
    exact ⟨k,hk,hbK,hC.normalized.2.1,hC.normalized.2.2.1⟩
  obtain ⟨_k,_hk,haK,_hV,_hU⟩ := hsub id strictMono_id
  refine ⟨hKD haK,?_,?_⟩
  · apply tendsto_of_strictMono_further
    intro j hj
    obtain ⟨k,hk,_ha,ht,_⟩ := hsub j hj
    exact ⟨k,hk,ht⟩
  · apply tendsto_of_strictMono_further
    intro j hj
    obtain ⟨k,hk,_ha,_,ht⟩ := hsub j hj
    exact ⟨k,hk,ht⟩

private theorem power_probability_index_congr (D : Domain)
    (w : ℕ → Plane → ℝ) (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ x ∈ D.region, 0 < w n x) (r : ℕ → ℝ)
    {i j : ℕ} (hi : 0 < r i) (hj : 0 < r j) (he : i=j) :
    domainPowerClosureProbability D (w i) (hw i) (hpos i) (r i) hi =
      domainPowerClosureProbability D (w j) (hw j) (hpos j) (r j) hj := by
  subst j
  rfl

/-- The original energy-concentration germ implies actual source concentration
at its prescribed point after one finite shift, under the original C² boundary. -/
theorem original_energy_concentration_source_tail (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (a : closure D.region) (hconc : EnergyConcentrationGerm D p q Z a) :
    (a : Plane) ∈ D.region ∧
      ∃ N : ℕ, ∃ hp : ∀ n, 2 ≤ p (n+N), ∃ hq : ∀ n, 2 ≤ q (n+N),
        Tendsto (fun n => domainPowerClosureProbability D (Z (n+N)).v
          (Z (n+N)).continuous_v (Z (n+N)).positive_v (p (n+N))
          (by linarith [hp n])) atTop (𝓝 (diracProba a)) ∧
        Tendsto (fun n => domainPowerClosureProbability D (Z (n+N)).u
          (Z (n+N)).continuous_u (Z (n+N)).positive_u (q (n+N))
          (by linarith [hq n])) atTop (𝓝 (diracProba a)) := by
  obtain ⟨N,hpE,_hqE,hV,_hU⟩ := hconc
  obtain ⟨M,hM⟩ := eventual_exponents_above_two hpt hqt
  have hp2 : ∀ n, 2 ≤ p (n+(M+N)) := fun n => (hM _ (by omega)).1
  have hq2 : ∀ n, 2 ≤ q (n+(M+N)) := fun n => (hM _ (by omega)).2
  have hsM : StrictMono (fun n : ℕ => n+M) := fun _ _ h => Nat.add_lt_add_right h M
  have hs : StrictMono (fun n : ℕ => n+(M+N)) := fun _ _ h => Nat.add_lt_add_right h (M+N)
  have hV2 : Tendsto (fun n => domainPowerClosureProbability D (Z (n+(M+N))).v
      (Z (n+(M+N))).continuous_v (Z (n+(M+N))).positive_v
      (p (n+(M+N))+1) (by linarith [hp2 n])) atTop (𝓝 (diracProba a)) := by
    apply (hV.comp hsM.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    exact power_probability_index_congr D (fun k => (Z k).v)
      (fun k => (Z k).continuous_v) (fun k => (Z k).positive_v)
      (fun k => p k+1) _ _ (Nat.add_assoc n M N)
  obtain ⟨ha,hsv,hsu⟩ := given_energy_source_probabilities D hg
    (fun n => p (n+(M+N))) (fun n => q (n+(M+N))) hp2 hq2
    (hpt.comp hs.tendsto_atTop) (hqt.comp hs.tendsto_atTop)
    (fun n => Z (n+(M+N))) (hEt.comp hs.tendsto_atTop) a hV2
  exact ⟨ha,M+N,hp2,hq2,hsv,hsu⟩

end PlanarArxiv.Concentration
