import CommonConcentrationBoundaryAtoms

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.CommonConcentration
open NormalizedBoundary

def domainInteriorCore (D : Domain) (δ : ℝ) : Set Plane :=
  closure D.region ∩ {x | δ ≤ infDist x (frontier D.region)}

theorem domainInteriorCore_compact (D : Domain) (δ : ℝ) :
    IsCompact (domainInteriorCore D δ) :=
  D.compact.inter_right (isClosed_le continuous_const (continuous_infDist_pt _))

theorem domainInteriorCore_subset (D : Domain) {δ : ℝ} (hδ : 0 < δ) :
    domainInteriorCore D δ ⊆ D.region := by
  intro x hx
  by_contra hnot
  have hfront := mem_frontier_of_not_mem D hx.1 hnot
  have hzero : infDist x (frontier D.region) = 0 := infDist_zero_of_mem hfront
  have hle := hx.2
  change δ ≤ infDist x (frontier D.region) at hle
  rw [hzero] at hle
  exact (not_le_of_gt hδ) hle

/-- The fixed compact interior set precedes all solutions, powers, sequences
and weak limits. Every atom of any such weak limit lies in this same set. -/
theorem actual_power_weak_atoms_in_fixed_compact (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (domainInteriorCore D δ) ∧
      domainInteriorCore D δ ⊆ D.region ∧
      ∀ p q : ℕ → ℝ, (∀ n, 2 ≤ p n) → (∀ n, 2 ≤ q n) →
      ∀ S : (n : ℕ) → Solution D (p n) (q n),
      ∀ w : ℕ → Plane → ℝ, ∀ hw : ∀ n, w n = (S n).u ∨ w n = (S n).v,
      ∀ b : ℕ → ℝ, ∀ hb : ∀ n, 0 < b n,
      ∀ μ : ProbabilityMeasure (closure D.region),
        Tendsto (fun n => solutionPowerClosureProbability (S n) (w n) (hw n) (b n) (hb n))
          atTop (𝓝 μ) →
        ∀ a : closure D.region, (a : Plane) ∉ domainInteriorCore D δ →
          (μ : Measure (closure D.region)) {a} = 0 := by
  obtain ⟨δ,γ,C,hδ,hγ,hC,hδ1,hbounds⟩ := actual_normalized_power_boundary_bounds D hg
  refine ⟨δ,hδ,domainInteriorCore_compact D δ,domainInteriorCore_subset D hδ,?_⟩
  intro p q hp hq S w hw b hb μ hweak a ha
  have hdist : infDist (a : Plane) (frontier D.region) < δ := by
    apply lt_of_not_ge
    intro hh
    exact ha ⟨a.property,hh⟩
  exact normalized_power_weak_limit_no_atom_in_strip D w
    (fun n => solution_component_continuous (S n) (hw n))
    (fun n => solution_component_positive (S n) (hw n)) b hb hγ
    (fun n => (hbounds (p n) (q n) (hp n) (hq n) (S n) (w n) (hw n) (b n) (hb n)).2.2.1)
    hweak a (by linarith)

/-- In particular, every actual Dirac concentration center belongs to a
single compact set strictly inside the original domain. -/
theorem actual_power_dirac_centers_in_fixed_compact (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ D.region ∧
      ∀ p q : ℕ → ℝ, (∀ n, 2 ≤ p n) → (∀ n, 2 ≤ q n) →
      ∀ S : (n : ℕ) → Solution D (p n) (q n),
      ∀ w : ℕ → Plane → ℝ, ∀ hw : ∀ n, w n = (S n).u ∨ w n = (S n).v,
      ∀ b : ℕ → ℝ, ∀ hb : ∀ n, 0 < b n,
      ∀ a : closure D.region,
        Tendsto (fun n => solutionPowerClosureProbability (S n) (w n) (hw n) (b n) (hb n))
          atTop (𝓝 (diracProba a)) → (a : Plane) ∈ K := by
  obtain ⟨δ,hδ,hcompact,hsub,hweak⟩ := actual_power_weak_atoms_in_fixed_compact D hg
  refine ⟨domainInteriorCore D δ,hcompact,hsub,?_⟩
  intro p q hp hq S w hw b hb a hlim
  by_contra hnot
  have hz := hweak p q hp hq S w hw b hb (diracProba a) hlim a hnot
  simp only [diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_apply_of_mem
    (mem_singleton a),one_ne_zero] at hz

end PlanarPDE.CommonConcentration
