import PaperFiniteSuperlevelLimitContradiction
import PaperFiniteSuperlevelSubsequence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

theorem finite_superlevel_no_energy_divergence (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {M:ℝ} (hM:0 ≤ M)
    (hu:∀n,∀x∈D.region,(Z n).u x ≤ M) (hv:∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (hfinite:FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v))
    (hPE:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop atTop) : False := by
  obtain ⟨k,hk,⟨A⟩⟩ := inverse_energy_finite_data_extraction D hg hconn p q hp hq hpt hqt Z hM hu hv F hF hfinite
  have hE0 := finite_superlevel_energy_zero D hg hconn p q
    (fun n=>by linarith [hp n]) (fun n=>by linarith [hq n]) hpt hqt Z hM hu hv F hF hfinite
  have hs n : 0 ≤ (solutionEnergy (Z (k n)))⁻¹ :=
    (inv_pos.mpr (actual_energy_pos D (hp (k n)) (hq (k n)) (Z (k n)))).le
  have G := scaled_finite_green_pair_convergence D hg (p∘k) (q∘k)
    (fun n=>(solutionEnergy (Z (k n)))⁻¹)
    (fun n=>by dsimp; linarith [hp (k n)]) (fun n=>by dsimp; linarith [hq (k n)]) hs
    (fun n=>Z (k n)) A.sourceV A.sourceU A.weakV A.weakU F hF
    (fun a=>(A.sourceV:Measure (closure D.region)).real {a})
    (fun a=>(A.sourceU:Measure (closure D.region)).real {a})
    (fun _ _=>measureReal_nonneg) (fun _ _=>measureReal_nonneg)
    (finite_atomic_of_support_subset A.sourceV F A.supportV)
    (finite_atomic_of_support_subset A.sourceU F A.supportU) (by
      intro K hK hKD hKF ε hε
      have hh := finite_superlevel_inverse_energy_sources_decay D hg hconn p q hp hq hpt hqt Z
        hM hu hv F hF hfinite hK hKD hKF ε hε
      simpa only [Function.comp_def] using hk.tendsto_atTop.eventually hh)
  exact inverse_energy_finite_limits_contradiction D hg (p∘k) (q∘k) (fun n=>hp (k n)) (fun n=>hq (k n))
    (fun n=>Z (k n)) (hE0.comp hk.tendsto_atTop) (hPE.comp hk.tendsto_atTop) hM
    (fun n=>hu (k n)) (fun n=>hv (k n)) F hF A G

/-- Full-sequence boundedness, including every finite initial exponent segment. -/
theorem finite_superlevel_energy_bddAbove (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {M:ℝ} (hM:0 ≤ M)
    (hu:∀n,∀x∈D.region,(Z n).u x ≤ M) (hv:∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (hfinite:FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v)) :
    BddAbove (Set.range (fun n=>P (p n) (q n)*solutionEnergy (Z n))) := by
  by_contra hb
  obtain ⟨j,hj,hPE⟩ := unbounded_real_sequence_cofinal hb
  have hpj := hpt.comp hj
  have hqj := hqt.comp hj
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hpj.eventually_gt_atTop 1).and (hqj.eventually_gt_atTop 1))
  let k := fun n:ℕ=>j (n+N)
  have hk : Tendsto k atTop atTop := hj.comp (tendsto_add_atTop_nat N)
  have hp n : 1<p (k n) := (hN (n+N) (Nat.le_add_left N n)).1
  have hq n : 1<q (k n) := (hN (n+N) (Nat.le_add_left N n)).2
  apply finite_superlevel_no_energy_divergence D hg hconn (p∘k) (q∘k) hp hq
    (hpt.comp hk) (hqt.comp hk) (fun n=>Z (k n)) hM (fun n=>hu (k n)) (fun n=>hv (k n)) F hF
    (hfinite.comp_tendsto hv (fun n x hx=>(Z n).positive_v x hx |>.le) k hk)
  exact hPE.comp (tendsto_add_atTop_nat N)

end PlanarArxiv.Concentration
