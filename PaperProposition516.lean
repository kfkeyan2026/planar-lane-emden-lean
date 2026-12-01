import PaperFiniteCoresData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Proposition 5.16 from the original bounded scaled energy and compact
positive exponent ratio. Every prescribed subsequence admits a further
subsequence carrying all conclusions together. -/
theorem proposition_5_16_original (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {k₀ k₁:ℝ} (hk₀:0<k₀)
    (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hB:∃B:ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B)
    (j:ℕ→ℕ) (hj:StrictMono j) :
    ∃k:ℕ→ℕ,StrictMono k ∧ ∃hp:∀n,0<p (j (k n)),∃hq:∀n,0<q (j (k n)),
      Nonempty (QuantizedFiniteCores D hg (fun n=>p (j (k n))) (fun n=>q (j (k n)))
        hp hq (fun n=>Z (j (k n))) k₀ k₁) := by
  obtain ⟨K,_hK,hKD,hex⟩ := original_energy_source_robin_extraction D hg
  obtain ⟨k,hk,L,_hL,hEt,hp₂,hq₂,A,hμ,hν,α,β,H⟩ := hex p q hpt hqt Z hB j hj
  let J := j∘k
  let p₁ := p∘J
  let q₁ := q∘J
  let Z₁ := fun n=>Z (J n)
  have hp : ∀n,0<p₁ n := fun n=>by dsimp [p₁,J]; linarith [hp₂ n]
  have hq : ∀n,0<q₁ n := fun n=>by dsimp [q₁,J]; linarith [hq₂ n]
  have hpt₁ : Tendsto p₁ atTop atTop := hpt.comp (hj.comp hk).tendsto_atTop
  have hqt₁ : Tendsto q₁ atTop atTop := hqt.comp (hj.comp hk).tendsto_atTop
  have hr : ∀n,q₁ n/p₁ n∈Icc k₀ k₁ := fun n=>hratio (J n)
  let E := AtomicEnergyData.toEnergyAtoms A hKD p₁ q₁ hp hq Z₁ hμ hν
  have hw := E.all_weights_quantized D hg hconn p₁ q₁ hp hq hpt₁ hqt₁ Z₁ hk₀ hr
  have hb := actual_unweighted_core_balance D hg hconn p₁ q₁ hp hq hpt₁ hqt₁ Z₁ hk₀ hr E A rfl α β H
  have hsum : L=8*Real.pi*Real.exp 1*(E.points.card:ℝ) := by
    calc
      L=∑a∈A.points,A.weightU a := A.sumU.symm
      _=∑_a∈A.points,8*Real.pi*Real.exp 1 :=
        Finset.sum_congr rfl (fun a ha=>(hw a ha).2)
      _=8*Real.pi*Real.exp 1*(E.points.card:ℝ) := by
        change _=8*Real.pi*Real.exp 1*(A.points.card:ℝ)
        simp only [Finset.sum_const,nsmul_eq_mul]
        ring
  refine ⟨k,hk,hp,hq,⟨{
    atoms := E
    nonempty := A.nonempty
    quantized := hw
    energy_limit := ?_
    balance := hb
    critical := finite_core_critical_configuration D hg E.points E.inside hb
    entry := ?_ }⟩⟩
  · simpa only [hsum] using hEt
  · intro ρ hρ hball hsep ξ hmax
    let G : EnergyAtomsGerm D p₁ q₁ Z₁ := ⟨0,hp,hq,E⟩
    exact (lemma_5_15_original D hg hconn p₁ q₁ hpt₁ hqt₁ Z₁ hk₀
      (Eventually.of_forall hr) G hρ hball hsep ξ hmax).2

/-- The integer energy limit applies to every finite-core description of
every extracted subsequence, not only to a chosen extraction. -/
theorem extracted_core_cardinality {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)} {N:ℕ}
    (hE:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop
      (𝓝 (8*Real.pi*Real.exp 1*(N:ℝ))))
    {j:ℕ→ℕ} (hj:StrictMono j) {hp:∀n,0<p (j n)} {hq:∀n,0<q (j n)}
    {k₀ k₁:ℝ} (Q:QuantizedFiniteCores D hg (p∘j) (q∘j) hp hq (fun n=>Z (j n)) k₀ k₁) :
    Q.atoms.points.card=N :=
  Q.card_of_energy_limit (hE.comp hj.tendsto_atTop)

end PlanarArxiv.Multicore
