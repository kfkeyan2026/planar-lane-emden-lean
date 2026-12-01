import AnnulusNonuniquenessActualOrbit
import AnnulusNonuniquenessRotatingLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AnnulusNonuniqueness
open NormalizedBoundary CommonConcentration LeastEnergy
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The two literal normalized energy probabilities on the same closure. -/
def NormalizedEnergyConcentrates {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n)) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (a : closure D.region) : Prop :=
  Tendsto (fun n=>domainPowerClosureProbability D (Z n).v (Z n).continuous_v
    (Z n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 (diracProba a)) ∧
  Tendsto (fun n=>domainPowerClosureProbability D (Z n).u (Z n).continuous_u
    (Z n).positive_u (q n+1) (by linarith [hq n])) atTop (𝓝 (diracProba a))

/-- Arbitrary prescribed positive errors are met by genuinely different
least-energy solutions, with inverse rotations tending to the identity and
the same actual two Dirac limits. -/
theorem close_rotated_concentrating_family (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hrot : ∀θ x,x∈D.region ↔ planeRotation θ x∈D.region)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (Z : ∀n,Solution D (p n) (q n)) (hZ : ∀n,IsLeastEnergy (Z n))
    (hhalf : ∀n,¬HalfTurnFixed (Z n)) (a : closure D.region)
    (hconc : NormalizedEnergyConcentrates Z hp hq a)
    (ε : ℕ→ℝ) (hε : ∀n,0<ε n) :
    ∃W : ∀n,Solution D (p n) (q n),
      (∀n,IsLeastEnergy (W n) ∧ closedPair (W n)≠closedPair (Z n) ∧ solutionSumDistance (W n) (Z n)<ε n) ∧
      NormalizedEnergyConcentrates W hp hq a := by
  have hs (n : ℕ) := distinct_nearby_rotated_solution hrot hg (by linarith [hp n] : 1<p n)
    (by linarith [hq n] : 1<q n) (Z n) (hZ n) (hhalf n) (hε n)
    (by positivity : (0:ℝ)<1/((n:ℝ)+1))
  choose θ hθ hl hd hc using hs
  have hθt : Tendsto θ atTop (𝓝 0) :=
    squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using (hθ n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n=>rotated hrot (Z n) (θ n),fun n=>⟨hl n,hd n,hc n⟩,?_,?_⟩
  · exact rotating_power_probability_tendsto D hrot θ hθt (fun n=>(Z n).v)
      (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v) (fun n=>p n+1)
      (fun n=>by linarith [hp n]) a hconc.1
  · exact rotating_power_probability_tendsto D hrot θ hθt (fun n=>(Z n).u)
      (fun n=>(Z n).continuous_u) (fun n=>(Z n).positive_u) (fun n=>q n+1)
      (fun n=>by linarith [hq n]) a hconc.2

/-- The original annulus path has one genuinely concentrating subsequence,
on which every prescribed sequence of positive tolerances admits distinct
least-energy competitors at the same exponents and the same concentration point. -/
theorem actual_annulus_close_concentrating_subsequence {a b : ℝ} (ha : 0<a) (hab : a<b)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution (annulusDomain a b ha hab) (p n) (q n))
    (hZ : ∀n,IsLeastEnergy (Z n)) :
    ∃j : ℕ→ℕ,StrictMono j ∧ ∃hp : ∀n,2≤p (j n), ∃hq : ∀n,2≤q (j n),
      ∃ξ : closure (annulus a b),(ξ:Plane)∈annulus a b ∧
      CommonEnergyConcentrates (fun n=>Z (j n)) hp hq ξ ∧
      ∀ε : ℕ→ℝ,(∀n,0<ε n) →
        ∃W : ∀n,Solution (annulusDomain a b ha hab) (p (j n)) (q (j n)),
          (∀n,IsLeastEnergy (W n) ∧ closedPair (W n)≠closedPair (Z (j n)) ∧
            solutionSumDistance (W n) (Z (j n))<ε n) ∧
          NormalizedEnergyConcentrates W hp hq ξ := by
  let D := annulusDomain a b ha hab
  have hhalf := least_energy_eventually_not_half_turn D (annulus_C4_graph ha hab)
    (annulus_preconnected ha) (by
      intro h; change a<‖(0:Plane)‖ ∧ _ at h; simpa using (ha.trans h.1))
    (annulus_rotation a b Real.pi) p q hpt hqt Z hZ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hhalf
  have hshift : StrictMono (fun n : ℕ=>n+N) := fun i j hij=>Nat.add_lt_add_right hij N
  obtain ⟨K,_hK,hKO,_hall,hleast⟩ := original_common_concentration_all_paths D
    (annulus_C4_graph ha hab) (annulus_preconnected ha)
  obtain ⟨k,_hk,hjk,hp,hq,ξ,hξ,hconc⟩ := hleast p q hpt hqt Z hZ (fun n=>n+N) hshift
  refine ⟨(fun n=>k n+N),hjk,hp,hq,ξ,hKO hξ,hconc,?_⟩
  intro ε hε
  exact close_rotated_concentrating_family D (annulus_C4_graph ha hab) (annulus_rotation a b)
    (fun n=>p (k n+N)) (fun n=>q (k n+N)) hp hq (fun n=>Z (k n+N))
    (fun n=>hZ (k n+N)) (fun n=>hN (k n+N) (Nat.le_add_left N (k n))) ξ
    ⟨hconc.1,hconc.2.1⟩ ε hε

end PlanarPDE.AnnulusNonuniqueness
