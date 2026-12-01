import LinearHigherWitnessRestriction
import LinearMemLpFiniteCover
import LinearSobolevFiniteCover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Finite patch data first construct global H2 weak derivatives. Weak
uniqueness identifies these fields with every local higher-exponent witness,
so finite-cover integrability upgrades the very same global fields. -/
theorem higher_second_finite_open_cover {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hcover : Ω ⊆ ⋃ i, U i) {u : E → ℝ} {p : ℝ≥0∞}
    (hloc : ∀ i, ∃ w : DeGiorgi.MemW1pWitness 2 u (Ω ∩ U i),
      SecondWitnessAtExponent p w) :
    ∃ w : DeGiorgi.MemW1pWitness 2 u Ω, SecondWitnessAtExponent p w := by
  classical
  have htwo : MemW2 u Ω := MemW2.finite_open_cover hΩ U hU hcover (by
    intro i
    obtain ⟨v,hv⟩ := hloc i
    exact ⟨v,fun j => (hv.2 j).choose.memW1p⟩)
  obtain ⟨w,hw⟩ := htwo
  let wd (j : Fin 2) := (hw j).someWitness
  have hlocal (i : ι) : SecondWitnessAtExponent p
      (w.restrict (hΩ.inter (hU i)) inter_subset_left) := by
    obtain ⟨v,hv⟩ := hloc i
    exact secondWitnessAtExponent_of_same_function (hΩ.inter (hU i)) _ v hv
  have hgrad (j : Fin 2) : MemLp (fun x => w.weakGrad x j) p (volume.restrict Ω) :=
    memLp_finite_open_cover hΩ U hU hcover (fun i => (hlocal i).1.2 j)
  refine ⟨w,⟨⟨memLp_finite_open_cover hΩ U hU hcover (fun i => (hlocal i).1.1),hgrad⟩,?_⟩⟩
  intro j
  refine ⟨wd j,⟨hgrad j,?_⟩⟩
  intro k
  apply memLp_finite_open_cover hΩ U hU hcover
  intro i
  obtain ⟨vd,hd⟩ := (hlocal i).2 j
  exact (witnessAtExponent_of_same_function (hΩ.inter (hU i))
    ((wd j).restrict (hΩ.inter (hU i)) inter_subset_left) vd hd).2 k

theorem memWkp_two_finite_open_cover {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hcover : Ω ⊆ ⋃ i, U i) {u : E → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hloc : ∀ i, ∃ w : DeGiorgi.MemW1pWitness 2 u (Ω ∩ U i),
      SecondWitnessAtExponent p w) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 p u Ω := by
  obtain ⟨w,hw⟩ := higher_second_finite_open_cover hΩ U hU hcover hloc
  exact secondWitnessAtExponent_memWkp hp hΩ w hw

/-- Actual compactness chooses the finite physical cover; no global high
integrability or global derivative representative is part of the input. -/
theorem higher_second_of_local_on_compact_closure {Ω : Set E} (hΩ : IsOpen Ω)
    (hc : IsCompact (closure Ω)) {u : E → ℝ} {p : ℝ≥0∞}
    (hloc : ∀ x ∈ closure Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ w : DeGiorgi.MemW1pWitness 2 u (Ω ∩ U), SecondWitnessAtExponent p w) :
    ∃ w : DeGiorgi.MemW1pWitness 2 u Ω, SecondWitnessAtExponent p w := by
  classical
  choose U hU hxU hreg using (fun x : closure Ω => hloc x x.property)
  have hcover : closure Ω ⊆ ⋃ x : closure Ω, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hU hcover
  apply higher_second_finite_open_cover hΩ (fun i : s => U i.val)
    (fun i => hU i.val) _ (fun i => hreg i.val)
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (subset_closure hx))
  obtain ⟨his,hxi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,his⟩,hxi⟩

end RadialPower.ProjectedLinear
