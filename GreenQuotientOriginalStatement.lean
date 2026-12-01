import GreenQuotientBoundedNorm
import GreenQuotientExponentGeometry
import PlanarPDE

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The original quotient on the actual fixed domain, over all nonzero Lr
sources. Its inverse is the unique zero-Dirichlet transposition solution. -/
def domainGreenQuotient (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) : ℝ :=
  letI : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  pdeGreenQuotient D.isOpen (D.compact.isBounded.subset subset_closure) hg p q hp hq

/-- Original Lemma `green-quotient-quantitative`. Both the uniform logarithmic
rate and the unrestricted exponent-path limit concern the same actual
Dirichlet inverse and the full source-space infimum. No operator, kernel,
trial, or asymptotic estimate is an input. -/
theorem original_green_quotient_quantitative (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧
      (∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
        let σ := 1/(p+1)+1/(q+1)
        0 < domainGreenQuotient D hg p q hp hq ∧
        |Real.log (domainGreenQuotient D hg p q hp hq/(4*Real.pi*Real.exp 1*σ))| ≤
          C*σ*Real.log (Real.exp 1/σ)) ∧
      (∀p q : ℕ → ℝ, ∀hp : ∀n, 2 ≤ p n, ∀hq : ∀n, 2 ≤ q n,
        Tendsto p atTop atTop → Tendsto q atTop atTop →
        Tendsto (fun n => domainGreenQuotient D hg (p n) (q n) (hp n) (hq n)/
          (1/(p n+1)+1/(q n+1))) atTop (𝓝 (4*Real.pi*Real.exp 1))) := by
  let hb : Bornology.IsBounded D.region := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨c,hc⟩ := D.nonempty
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp D.isOpen c hc
  let R := ε/8
  have hR : 0 < R := by dsimp [R]; positivity
  have hinside : closedBall c (4*R) ⊆ D.region :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  let L := diam (closure D.region)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hdiam : ∀x∈closure D.region, ∀y∈D.region, ‖x-y‖ < L := by
    intro x hx y hy
    have hd := dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)
    rw [← dist_eq_norm] 
    dsimp [L]
    linarith
  obtain ⟨C,hC,hbudget⟩ := pdeGreenQuotient_budget_of_sharp_operator D.isOpen hb hg hL hR hinside
  have hquant : ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      let σ := 1/(p+1)+1/(q+1)
      0 < domainGreenQuotient D hg p q hp hq ∧
      |Real.log (domainGreenQuotient D hg p q hp hq/(4*Real.pi*Real.exp 1*σ))| ≤
        C*σ*Real.log (Real.exp 1/σ) := by
    intro p q hp hq
    let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
    let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
    apply hbudget p q hp hq
    intro f
    obtain ⟨hr,hs,hh,hrs,hhs,hexp⟩ := original_young_exponents hp hq
    have hn := boundedGreenToLp_sharp_norm_bound D.isOpen hb hg hL
      (zero_lt_one.trans_le hr) hh hs hrs hhs hexp hdiam f
    simpa only [one_div_one_div,add_comm (1/(1/(p+1)+1/(q+1))) 1] using hn
  refine ⟨C,hC,hquant,?_⟩
  intro p q hp hq hpt hqt
  apply normalized_quotient_tendsto
    (Eventually.of_forall (fun n => (exponent_sigma_bounds (hp n) (hq n)).1))
    (Eventually.of_forall (fun n => (hquant (p n) (q n) (hp n) (hq n)).1))
    (exponent_sigma_tendsto_zero hpt hqt)
  exact Eventually.of_forall (fun n => (hquant (p n) (q n) (hp n) (hq n)).2)

/-- The same original estimate also gives the limit along arbitrary filters,
not only sequences; there is still no condition on the exponent ratio. -/
theorem original_green_quotient_path_limit (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : ∀n, 2 ≤ p n) (hq : ∀n, 2 ≤ q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop) :
    Tendsto (fun n => domainGreenQuotient D hg (p n) (q n) (hp n) (hq n)/
      (1/(p n+1)+1/(q n+1))) l (𝓝 (4*Real.pi*Real.exp 1)) := by
  obtain ⟨C,_hC,hquant,_hseq⟩ := original_green_quotient_quantitative D hg
  apply normalized_quotient_tendsto
    (Eventually.of_forall (fun n => (exponent_sigma_bounds (hp n) (hq n)).1))
    (Eventually.of_forall (fun n => (hquant (p n) (q n) (hp n) (hq n)).1))
    (exponent_sigma_tendsto_zero hpt hqt)
  exact Eventually.of_forall (fun n => (hquant (p n) (q n) (hp n) (hq n)).2)

end PlanarPDE.GreenQuotient
