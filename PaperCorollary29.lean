import PaperSinglePeakConclusion
import PaperPeakProductLiminf

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Original-sequence extraction below the second mass threshold. The
energy limit is identified with the given L, and every conclusion uses the
same further subsequence of every prescribed initial subsequence. -/
theorem single_peak_original_extraction (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ D.region ∧
      ∀ p q : ℕ → ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀ n, Solution D (p n) (q n), ∀ L : ℝ,
      Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 L) →
      L < 16*Real.pi*Real.exp 1 →
      ∀ j : ℕ → ℕ, StrictMono j →
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∃ hp : ∀ n, 2 ≤ p (j (k n)), ∃ hq : ∀ n, 2 ≤ q (j (k n)),
        ∃ a : closure D.region, (a : Plane) ∈ K ∧
          SinglePeakConclusion D hg (fun n => p (j (k n))) (fun n => q (j (k n)))
            (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
            (fun n => Z (j (k n))) L a := by
  obtain ⟨K,hKc,hKD,hbase⟩ := original_energy_source_robin_extraction D hg
  refine ⟨K,hKc,hKD,?_⟩
  intro p q hpt hqt Z L hEt hL j hj
  obtain ⟨B,hbound⟩ := hEt.isBoundedUnder_le.bddAbove_range
  have hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B :=
    fun n => hbound (mem_range_self n)
  obtain ⟨k,hk,L',hL',hEt',hp,hq,A,hμ,hν,α,β,hC⟩ :=
    hbase p q hpt hqt Z ⟨B,hB⟩ j hj
  have he : L'=L := tendsto_nhds_unique hEt' (hEt.comp (hj.comp hk).tendsto_atTop)
  subst L'
  obtain ⟨a,hF,haK,_,_,_⟩ := atomic_energy_singleton_below_threshold D A hL
  refine ⟨k,hk,hp,hq,a,haK,?_⟩
  exact actual_single_peak_conclusion D hg A
    (fun n => p (j (k n))) (fun n => q (j (k n)))
    (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
    (hpt.comp (hj.comp hk).tendsto_atTop) (hqt.comp (hj.comp hk).tendsto_atTop)
    (fun n => Z (j (k n))) (fun n => hB (j (k n))) hμ hν hKD
    α β hC.weakV hC.weakU hC.atomicV hC.atomicU hEt' hF

theorem tendsto_of_strictMono_further {X : Type*} {x : ℕ → X} {l : Filter X}
    (h : ∀ j : ℕ → ℕ, StrictMono j →
      ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => x (j (k n))) atTop l) :
    Tendsto x atTop l := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨m,_hm,hjm⟩ := strictMono_subseq_of_tendsto_atTop hj
  obtain ⟨k,_hk,ht⟩ := h (j ∘ m) hjm
  exact ⟨m ∘ k,ht⟩

/-- Corollary 2.9 under exactly the original exponent/energy assumptions.
The point and Green profile are subsequential; both scalar source-product
limits and the peak-product liminf hold along the full original sequence. -/
theorem corollary_2_9 (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ D.region ∧
      ∀ p q : ℕ → ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀ n, Solution D (p n) (q n), ∀ L : ℝ,
      Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 L) →
      L < 16*Real.pi*Real.exp 1 →
      Tendsto (fun n => (∫ x in D.region, ((Z n).v x)^(p n)) *
        (∫ x in D.region, ((Z n).u x)^(q n)) /
          (sigma (p n) (q n)*solutionEnergy (Z n))) atTop (𝓝 (4*Real.pi)) ∧
      Tendsto (fun n => (∫ x in D.region, ((Z n).v x)^(p n)) *
        (∫ x in D.region, ((Z n).u x)^(q n)) /
          (solutionEnergy (Z n))^2) atTop (𝓝 (8*Real.pi/L)) ∧
      ((L/(8*Real.pi) : ℝ) : EReal) ≤
        liminf (fun n => ((peak D (Z n).u*peak D (Z n).v : ℝ) : EReal)) atTop ∧
      ∀ j : ℕ → ℕ, StrictMono j →
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∃ hp : ∀ n, 2 ≤ p (j (k n)), ∃ hq : ∀ n, 2 ≤ q (j (k n)),
        ∃ a : closure D.region, (a : Plane) ∈ K ∧
          SinglePeakConclusion D hg (fun n => p (j (k n))) (fun n => q (j (k n)))
            (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
            (fun n => Z (j (k n))) L a := by
  obtain ⟨K,hKc,hKD,hbase⟩ := single_peak_original_extraction D hg
  refine ⟨K,hKc,hKD,?_⟩
  intro p q hpt hqt Z L hEt hL
  have hsub := hbase p q hpt hqt Z L hEt hL
  have hfirst : Tendsto (fun n => (∫ x in D.region, ((Z n).v x)^(p n)) *
      (∫ x in D.region, ((Z n).u x)^(q n)) /
        (sigma (p n) (q n)*solutionEnergy (Z n))) atTop (𝓝 (4*Real.pi)) := by
    apply tendsto_of_strictMono_further
    intro j hj
    obtain ⟨k,hk,_hp,_hq,a,_ha,hC⟩ := hsub j hj
    exact ⟨k,hk,hC.product_sigma⟩
  have hsecond : Tendsto (fun n => (∫ x in D.region, ((Z n).v x)^(p n)) *
      (∫ x in D.region, ((Z n).u x)^(q n)) /
        (solutionEnergy (Z n))^2) atTop (𝓝 (8*Real.pi/L)) := by
    apply tendsto_of_strictMono_further
    intro j hj
    obtain ⟨k,hk,_hp,_hq,a,_ha,hC⟩ := hsub j hj
    exact ⟨k,hk,hC.product_energy⟩
  obtain ⟨_k,_hk,_hp,_hq,_a,_ha,hC⟩ := hsub id strictMono_id
  have hLpos : 0 < L := (by unfold atomMass; positivity : 0 < atomMass).trans_le hC.lower
  exact ⟨hfirst,hsecond,actual_peak_product_liminf D p q hpt hqt Z hLpos hsecond,hsub⟩

end PlanarArxiv.Concentration
