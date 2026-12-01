import PaperConcentrationMeasures
import PaperEnergyExtraction
import CommonConcentrationInteriorCompact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration

/-- Finite, distinct common centers and separate energy weights, as in 2.6.
The finite measures are explicitly identified with their Dirac sums. -/
structure AtomicEnergyData (D : Domain) (K : Set PlanarPDE.Plane) (L : ℝ) where
  points : Finset (closure D.region)
  nonempty : points.Nonempty
  centers : ∀a∈points,(a : PlanarPDE.Plane)∈K
  weightU : closure D.region→ℝ
  weightV : closure D.region→ℝ
  lowerU : ∀a∈points,atomMass≤weightU a
  lowerV : ∀a∈points,atomMass≤weightV a
  sumU : (∑a∈points,weightU a)=L
  sumV : (∑a∈points,weightV a)=L
  cardinal : points.card≤⌊L/atomMass⌋₊
  measureU : FiniteMeasure (closure D.region)
  measureV : FiniteMeasure (closure D.region)
  atomicU : (measureU : Measure (closure D.region))=
    ∑a∈points,ENNReal.ofReal (weightU a) • Measure.dirac a
  atomicV : (measureV : Measure (closure D.region))=
    ∑a∈points,ENNReal.ofReal (weightV a) • Measure.dirac a

/-- Proposition 2.6 under the original C² boundary hypothesis and arbitrary
exponent paths. The compact interior set is chosen before every sequence. -/
theorem proposition_2_6 (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃ K : Set PlanarPDE.Plane, IsCompact K ∧ K⊆D.region ∧
      ∀ p q : ℕ→ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀n,Solution D (p n) (q n),
      (∃ B : ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) →
      ∀ j : ℕ→ℕ, StrictMono j →
      ∃ k : ℕ→ℕ, StrictMono k ∧ ∃ L : ℝ, atomMass≤L ∧
        Tendsto (fun n=>P (p (j (k n))) (q (j (k n)))*solutionEnergy (Z (j (k n)))) atTop (𝓝 L) ∧
        ∃ hp : ∀n,2≤p (j (k n)), ∃ hq : ∀n,2≤q (j (k n)),
        ∃ A : AtomicEnergyData D K L,
        Tendsto (fun n=>Real.toNNReal (P (p (j (k n))) (q (j (k n)))) •
          domainPowerClosureFinite D (Z (j (k n))).v (Z (j (k n))).continuous_v
            (p (j (k n))+1) (by linarith [hp n])) atTop (𝓝 A.measureV) ∧
        Tendsto (fun n=>Real.toNNReal (P (p (j (k n))) (q (j (k n)))) •
          domainPowerClosureFinite D (Z (j (k n))).u (Z (j (k n))).continuous_u
            (q (j (k n))+1) (by linarith [hq n])) atTop (𝓝 A.measureU) := by
  classical
  obtain ⟨δ,_hδ,hcompact,hsub,hinterior⟩ := actual_power_weak_atoms_in_fixed_compact D hg
  refine ⟨domainInteriorCore D δ,hcompact,hsub,?_⟩
  intro p q hpt hqt Z hB j hj
  obtain ⟨k,hk,L,hL,hEt,hp,hq,νv,νu,hv,hu⟩ := common_weak_subsequence D hg p q hpt hqt Z hB j hj
  let J := j ∘ k
  change ∀n,2≤p (J n) at hp
  change ∀n,2≤q (J n) at hq
  change Tendsto (fun n=>P (p (J n)) (q (J n))*solutionEnergy (Z (J n))) atTop (𝓝 L) at hEt
  have hJ := hj.comp hk
  have hmass : 0<atomMass := by unfold atomMass; positivity
  have hL0 : 0<L := hmass.trans_le hL
  obtain ⟨F,hF,hFu,hFv,hweights,hdu,hdv,hsu,hsv,hcard⟩ :=
    actual_common_atomic_probabilities D (fun n=>p (J n)) (fun n=>q (J n)) hp hq
      (hpt.comp hJ.tendsto_atTop) (hqt.comp hJ.tendsto_atTop) (fun n=>Z (J n)) hL0 hEt hv hu
  have hcenters : ∀a∈F,(a : PlanarPDE.Plane)∈domainInteriorCore D δ := by
    intro a ha
    by_contra hnot
    have hz := hinterior (fun n=>p (J n)) (fun n=>q (J n)) hp hq (fun n=>Z (J n))
      (fun n=>(Z (J n)).u) (fun _=>Or.inl rfl) (fun n=>q (J n)+1)
      (fun n=>by linarith [hq n]) νu hu a hnot
    have hw := (hweights a ha).1
    rw [measureReal_def,hz,ENNReal.toReal_zero] at hw
    exact (not_le_of_gt (by positivity : 0<8*Real.pi*Real.exp 1/L)) hw
  let θu := fun a=>L*(νu : Measure (closure D.region)).real {a}
  let θv := fun a=>L*(νv : Measure (closure D.region)).real {a}
  have hθu : ∀a∈F,atomMass≤θu a := by
    intro a ha
    have h := (div_le_iff₀ hL0).mp (hweights a ha).1
    change 8*Real.pi*Real.exp 1≤L*_ at ⊢
    linarith only [h]
  have hθv : ∀a∈F,atomMass≤θv a := by
    intro a ha
    have h := (div_le_iff₀ hL0).mp (hweights a ha).2
    change 8*Real.pi*Real.exp 1≤L*_ at ⊢
    linarith only [h]
  have hsumu : (∑a∈F,θu a)=L := by dsimp [θu]; rw [←Finset.mul_sum,hsu,mul_one]
  have hsumv : (∑a∈F,θv a)=L := by dsimp [θv]; rw [←Finset.mul_sum,hsv,mul_one]
  have hcount : F.card≤⌊L/atomMass⌋₊ := by
    apply (Nat.le_floor_iff (div_nonneg hL0.le hmass.le)).mpr
    apply (le_div_iff₀ hmass).mpr
    have h := (mul_le_mul_of_nonneg_right hcard hL0.le)
    have he : (F.card : ℝ)*(8*Real.pi*Real.exp 1/L)*L=(F.card : ℝ)*atomMass := by
      rw [mul_assoc,div_mul_cancel₀ _ hL0.ne']
      rfl
    rw [he,one_mul] at h
    exact h
  let A : AtomicEnergyData D (domainInteriorCore D δ) L :=
    { points:=F, nonempty:=hF, centers:=hcenters, weightU:=θu, weightV:=θv,
      lowerU:=hθu, lowerV:=hθv, sumU:=hsumu, sumV:=hsumv, cardinal:=hcount,
      measureU:=Real.toNNReal L • νu.toFiniteMeasure,
      measureV:=Real.toNNReal L • νv.toFiniteMeasure,
      atomicU:=scaled_probability_atomic νu F hL0.le hdu,
      atomicV:=scaled_probability_atomic νv F hL0.le hdv }
  have hP (n : ℕ) : 0≤P (p (J n)) (q (J n)) :=
    (harmonic_exponent_normalization (hp n) (hq n)).1.le
  have hEv (n : ℕ) : solutionEnergy (Z (J n))=∫x in D.region,((Z (J n)).v x)^(p (J n)+1) :=
    (LevelTest.solution_energy D (by linarith [hp n]) (by linarith [hq n]) (Z (J n))).2.1
  have hEu (n : ℕ) : solutionEnergy (Z (J n))=∫x in D.region,((Z (J n)).u x)^(q (J n)+1) := by
    obtain ⟨_,hEv,hvu⟩ := LevelTest.solution_energy D
      (by linarith [hp n]) (by linarith [hq n]) (Z (J n))
    exact hEv.trans hvu
  refine ⟨k,hk,L,hL,hEt,hp,hq,A,?_,?_⟩
  · exact scaled_domain_powers_tendsto D (fun n=>(Z (J n)).v)
      (fun n=>(Z (J n)).continuous_v) (fun n=>(Z (J n)).positive_v)
      (fun n=>p (J n)+1) (fun n=>by linarith [hp n]) (fun n=>P (p (J n)) (q (J n))) hP
      (hEt.congr (fun n=>by rw [hEv n])) hv
  · exact scaled_domain_powers_tendsto D (fun n=>(Z (J n)).u)
      (fun n=>(Z (J n)).continuous_u) (fun n=>(Z (J n)).positive_u)
      (fun n=>q (J n)+1) (fun n=>by linarith [hq n]) (fun n=>P (p (J n)) (q (J n))) hP
      (hEt.congr (fun n=>by rw [hEu n])) hu

end PlanarArxiv.Concentration
