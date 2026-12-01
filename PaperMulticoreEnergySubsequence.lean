import PaperMulticoreEnergyData
import PaperSourceRobinExtraction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Reindexing preserves precisely the given energy atoms. -/
def EnergyAtoms.subsequence {D : Domain} {p q : ℕ → ℝ}
    {hp : ∀ n, 0<p n} {hq : ∀ n, 0<q n} {Z : ∀ n, Solution D (p n) (q n)}
    (A : EnergyAtoms D p q hp hq Z) (j : ℕ → ℕ) (hj : StrictMono j) :
    EnergyAtoms D (p∘j) (q∘j) (fun n => hp (j n)) (fun n => hq (j n)) (fun n => Z (j n)) where
  points := A.points
  inside := A.inside
  weightV := A.weightV
  weightU := A.weightU
  positiveV := A.positiveV
  positiveU := A.positiveU
  measureV := A.measureV
  measureU := A.measureU
  atomicV := A.atomicV
  atomicU := A.atomicU
  limitV := A.limitV.comp hj.tendsto_atTop
  limitU := A.limitU.comp hj.tendsto_atTop

theorem finite_real_dirac_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [DecidableEq X]
    (F : Finset X) (c : X → ℝ) (a : X) :
    (∑ b ∈ F, ENNReal.ofReal (c b) • Measure.dirac b) {a} =
      if a∈F then ENNReal.ofReal (c a) else 0 := by
  classical
  rw [Measure.finsetSum_apply]
  simp [Measure.smul_apply,Measure.dirac_apply',Pi.single_apply,eq_comm]

/-- A positive finite atomic measure fixes both its support and all its
weights. This identifies re-extracted energy data with the given data. -/
theorem positive_finite_atomic_measure_unique {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {F G : Finset X} {c d : X → ℝ}
    (hc : ∀ a∈F,0<c a) (hd : ∀ a∈G,0<d a)
    (he : (∑ a∈F,ENNReal.ofReal (c a) • Measure.dirac a) =
      ∑ a∈G,ENNReal.ofReal (d a) • Measure.dirac a) :
    F=G ∧ ∀ a∈F,c a=d a := by
  classical
  have hs (a : X) := congrArg (fun μ : Measure X => μ {a}) he
  simp only [finite_real_dirac_singleton] at hs
  have hFG : F=G := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      by_contra hb
      have hh := hs a
      rw [if_pos ha,if_neg hb] at hh
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (hc a ha))) hh
    · intro hb
      by_contra ha
      have hh := hs a
      rw [if_neg ha,if_pos hb] at hh
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (hd a hb))) hh.symm
  refine ⟨hFG,?_⟩
  intro a ha
  have hb : a∈G := hFG ▸ ha
  have hh := hs a
  rw [if_pos ha,if_pos hb] at hh
  simpa only [ENNReal.toReal_ofReal (hc a ha).le,ENNReal.toReal_ofReal (hd a hb).le]
    using congrArg ENNReal.toReal hh

/-- The original Section 2 extraction, applied to a given concentration,
has exactly its original atoms and weights; all source and Robin facts
therefore belong to that same given concentration. -/
theorem EnergyAtoms.source_robin_subsequence (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n,0<p n) (hq : ∀ n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n,Solution D (p n) (q n)) (A : EnergyAtoms D p q hp hq Z) :
    ∃ (K : Set Plane) (L : ℝ) (j : ℕ → ℕ), IsCompact K ∧ K⊆D.region ∧ StrictMono j ∧
      ∃ E : AtomicEnergyData D K L,
      E.points=A.points ∧ E.measureV=A.measureV ∧ E.measureU=A.measureU ∧
      (∀ a∈A.points,E.weightV a=A.weightV a ∧ E.weightU a=A.weightU a) ∧
      ∃ α β : FiniteMeasure (closure D.region),
        SourceRobinConclusion D hg E (p∘j) (q∘j) (fun n => hp (j n)) (fun n => hq (j n))
          (fun n => Z (j n)) α β := by
  obtain ⟨_hEt,B,_hB,hbound⟩ := energy_bound_of_finite_energy_limit D p q hp hq hpt hqt Z A.limitV
  obtain ⟨K,hK,hKD,hbase⟩ := original_energy_source_robin_extraction D hg
  obtain ⟨j,hj,L,_hL,_ht,_hp,_hq,E,hEV,hEU,α,β,hS⟩ :=
    hbase p q hpt hqt Z ⟨B,hbound⟩ id strictMono_id
  have heV : E.measureV=A.measureV := tendsto_nhds_unique hEV (A.limitV.comp hj.tendsto_atTop)
  have heU : E.measureU=A.measureU := tendsto_nhds_unique hEU (A.limitU.comp hj.tendsto_atTop)
  have heVp : (E.measureV : Measure (closure D.region))=(A.measureV : Measure (closure D.region)) := congrArg (fun μ : FiniteMeasure (closure D.region) => (μ : Measure (closure D.region))) heV
  have heUp : (E.measureU : Measure (closure D.region))=(A.measureU : Measure (closure D.region)) := congrArg (fun μ : FiniteMeasure (closure D.region) => (μ : Measure (closure D.region))) heU
  rw [E.atomicV,A.atomicV] at heVp
  rw [E.atomicU,A.atomicU] at heUp
  have hmass : 0<atomMass := by unfold atomMass; positivity
  obtain ⟨hpoints,hweightsV⟩ := positive_finite_atomic_measure_unique
    (fun a ha => hmass.trans_le (E.lowerV a ha)) A.positiveV heVp
  obtain ⟨_,hweightsU⟩ := positive_finite_atomic_measure_unique
    (fun a ha => hmass.trans_le (E.lowerU a ha)) A.positiveU heUp
  refine ⟨K,L,j,hK,hKD,hj,E,hpoints,heV,heU,?_,α,β,?_⟩
  · intro a ha
    have he : a∈E.points := hpoints.symm ▸ ha
    exact ⟨hweightsV a he,hweightsU a he⟩
  · exact hS

end PlanarArxiv.Multicore
