import CommonConcentrationInputDirac
import CommonConcentrationSamePointAssembly
import LeastEnergyHamiltonian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.CommonConcentration
open NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem c4_graph_implies_c2_graph {Ω : Set Plane} {x : Plane}
    (h : C4GraphBoundaryAt Ω x) : C2GraphBoundaryAt Ω x := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hG,hx,hΩ⟩ := h
  exact ⟨e,a,ψ,I,W,c,hW,hI,hψ.of_le (by norm_num),hc,hG,hx,hΩ⟩

theorem common_concentration_subsequence_above_two (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) :
    ∃k : ℕ→ℕ,StrictMono k ∧ ∃a : closure D.region,
      CommonEnergyConcentrates (fun n=>Z (k n)) (fun n=>hp (k n)) (fun n=>hq (k n)) a := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  let μV := fun n=>domainPowerClosureProbability D (Z n).v (Z n).continuous_v
    (Z n).positive_v (p n+1) (by linarith [hp n])
  obtain ⟨μ,k,hk,hweak⟩ := compact_probability_subsequence μV
  have hlim : Tendsto (fun n=>domainPowerClosureProbability D (Z (k n)).v (Z (k n)).continuous_v
      (Z (k n)).positive_v (p (k n)+1) (by linarith [hp (k n)])) atTop (𝓝 μ) := by
    simpa only [μV,Function.comp_def] using hweak
  have hE' : Tendsto (fun n=>(2*p (k n)*q (k n)/(p (k n)+q (k n)))*solutionEnergy (Z (k n)))
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := hEt.comp hk.tendsto_atTop
  obtain ⟨a,ha⟩ := actual_input_weak_limit_is_dirac D hg
    (fun n=>p (k n)) (fun n=>q (k n)) (fun n=>hp (k n)) (fun n=>hq (k n))
    (hpt.comp hk.tendsto_atTop) (hqt.comp hk.tendsto_atTop) (fun n=>Z (k n)) hE' μ hlim
  rw [ha] at hlim
  exact ⟨k,hk,a,actual_common_energy_concentrates_of_input D hg
    (fun n=>p (k n)) (fun n=>q (k n)) (fun n=>hp (k n)) (fun n=>hq (k n))
    (hpt.comp hk.tendsto_atTop) (hqt.comp hk.tendsto_atTop) (fun n=>Z (k n)) hE' a hlim⟩

/-- The original conclusion for a prescribed subsequence: only the chosen
further subsequence is past the finite small-exponent prefix. -/
def HasCommonConcentrationSubsequence {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n)) (K : Set Plane) (j : ℕ→ℕ) : Prop :=
  ∃k : ℕ→ℕ,StrictMono k ∧ StrictMono (j∘k) ∧
    ∃hp : ∀n,2≤p (j (k n)), ∃hq : ∀n,2≤q (j (k n)),
    ∃a : closure D.region,(a : Plane)∈K ∧
      CommonEnergyConcentrates (fun n=>Z (j (k n))) hp hq a

theorem eventual_exponents_above_two {p q : ℕ→ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    ∃N : ℕ,∀n≥N,2≤p n ∧ 2≤q n := by
  exact eventually_atTop.mp ((hp.eventually (eventually_ge_atTop 2)).and
    (hq.eventually (eventually_ge_atTop 2)))

theorem least_energy_limit_without_prefix_restriction (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (hZ : ∀n,LeastEnergy.IsLeastEnergy (Z n)) :
    Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
  obtain ⟨N,hN⟩ := eventual_exponents_above_two hpt hqt
  have hshift : StrictMono (fun n : ℕ=>n+N) := fun i j hij=>Nat.add_lt_add_right hij N
  obtain ⟨_C,_hC,_hex,_hl,_hb,_hli,hlimit⟩ := LeastEnergy.original_least_energy_all_exponents D hg hconn
  have ht := hlimit (fun n=>p (n+N)) (fun n=>q (n+N))
    (fun n=>(hN (n+N) (Nat.le_add_left N n)).1)
    (fun n=>(hN (n+N) (Nat.le_add_left N n)).2)
    (hpt.comp hshift.tendsto_atTop) (hqt.comp hshift.tendsto_atTop)
    (fun n=>Z (n+N)) (fun n=>hZ (n+N))
  exact (tendsto_add_atTop_iff_nat N).mp ht

/-- Full original proposition: one compact interior set precedes all paths;
every prescribed subsequence has a further common Dirac subsequence, with
both literal energy measures and both scaled finite measures. -/
theorem original_common_concentration_all_paths (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃K : Set Plane,IsCompact K ∧ K⊆D.region ∧
      (∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z : ∀n,Solution D (p n) (q n),
        Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
          atTop (𝓝 (8*Real.pi*Real.exp 1)) →
        ∀j : ℕ→ℕ,StrictMono j → HasCommonConcentrationSubsequence Z K j) ∧
      (∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z : ∀n,Solution D (p n) (q n),(∀n,LeastEnergy.IsLeastEnergy (Z n)) →
        ∀j : ℕ→ℕ,StrictMono j → HasCommonConcentrationSubsequence Z K j) := by
  obtain ⟨K,hK,hsub,hcenter⟩ := actual_power_dirac_centers_in_fixed_compact D
    (fun x hx=>c4_graph_implies_c2_graph (hg x hx))
  have hall : ∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀Z : ∀n,Solution D (p n) (q n),
      Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
        atTop (𝓝 (8*Real.pi*Real.exp 1)) →
      ∀j : ℕ→ℕ,StrictMono j → HasCommonConcentrationSubsequence Z K j := by
    intro p q hpt hqt Z hEt j hj
    obtain ⟨N,hN⟩ := eventual_exponents_above_two (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    let t := fun n : ℕ=>j (n+N)
    have ht : StrictMono t := hj.comp (fun i k hik=>Nat.add_lt_add_right hik N)
    have hp (n : ℕ) : 2≤p (t n) := (hN (n+N) (Nat.le_add_left N n)).1
    have hq (n : ℕ) : 2≤q (t n) := (hN (n+N) (Nat.le_add_left N n)).2
    obtain ⟨k,hk,a,ha⟩ := common_concentration_subsequence_above_two D hg
      (fun n=>p (t n)) (fun n=>q (t n)) hp hq (hpt.comp ht.tendsto_atTop)
      (hqt.comp ht.tendsto_atTop) (fun n=>Z (t n)) (hEt.comp ht.tendsto_atTop)
    have hka : StrictMono (fun n=>k n+N) := fun i n hin=>Nat.add_lt_add_right (hk hin) N
    have hmem : (a : Plane)∈K := hcenter
      (fun n=>p (t (k n))) (fun n=>q (t (k n))) (fun n=>hp (k n)) (fun n=>hq (k n))
      (fun n=>Z (t (k n))) (fun n=>(Z (t (k n))).v) (fun _=>Or.inr rfl)
      (fun n=>p (t (k n))+1) (fun n=>by linarith [hp (k n)]) a ha.1
    exact ⟨(fun n=>k n+N),hka,hj.comp hka,(fun n=>hp (k n)),(fun n=>hq (k n)),a,hmem,ha⟩
  refine ⟨K,hK,hsub,hall,?_⟩
  intro p q hp hq Z hZ j hj
  exact hall p q hp hq Z (least_energy_limit_without_prefix_restriction D hg hconn p q hp hq Z hZ) j hj

end PlanarPDE.CommonConcentration
