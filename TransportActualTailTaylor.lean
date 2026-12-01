import TransportSourceTaylor
import FiniteTailActualGerm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

/-- A uniform source C2 estimate gives the genuine parameter Taylor
remainder of both literal finite tails in radial C2. -/
theorem actual_tail_quadratic_two_jet_of_source_bounds {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D →
      ∀ S : Set (ℝ×(ℝ×ℝ)), IsOpen S → Convex ℝ S →
      (∀ z ∈ S, 0 < z.1 ∧ 1 < 1/z.1 ∧ 1 < z.2.1/z.1 ∧ -(z.2.1/z.1) < z.2.2) →
      (∀ t ≥ 1, ContDiffOn ℝ 2 (fun z => finiteSourceMapU z t) S ∧
        ContDiffOn ℝ 2 (fun z => finiteSourceMapV z t) S) →
      (∀ n ≤ 1, ∀ z ∈ S, ∀ v,
        ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) z v) (Ici 1) ∧
        ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) z v) (Ici 1)) →
      (∀ n ≤ 2, ∀ t ≥ 1, ∀ z ∈ S,
        ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) z‖+
          ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) z‖ ≤ D*t^(-m)) →
      ∀ z ∈ S, ∀ w ∈ S, ‖w-z‖ ≤ 1 →
      let RU := fun r => finiteValueTailU w r-finiteValueTailU z r-
        fderiv ℝ (fun y => finiteValueTailU y r) z (w-z)
      let RV := fun r => finiteValueTailV w r-finiteValueTailV z r-
        fderiv ℝ (fun y => finiteValueTailV y r) z (w-z)
      ContDiffOn ℝ 2 RU (Ioi 1) ∧ ContDiffOn ℝ 2 RV (Ioi 1) ∧
      ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j RU r|+|iteratedDeriv j RV r| ≤ C*D*‖w-z‖^2*r^(2-m-(j:ℝ)) := by
  obtain ⟨C,hC,hTaylor⟩ := parameter_tail_quadratic_two_jet (H:=ℝ×(ℝ×ℝ)) hm
  refine ⟨2*C,by positivity,?_⟩
  intro D hD S hS hconv hvalid hreg hcont hb z hz w hw hzw
  have hbU : ∀ n ≤ 2, ∀ t ≥ 1, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) x‖ ≤ D*t^(-m) := by
    intro n hn t ht x hx
    have hh := hb n hn t ht x hx
    linarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) x)]
  have hbV : ∀ n ≤ 2, ∀ t ≥ 1, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) x‖ ≤ D*t^(-m) := by
    intro n hn t ht x hx
    have hh := hb n hn t ht x hx
    linarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) x)]
  have hU := hTaylor D hD S hS hconv finiteSourceMapV (fun t ht => (hreg t ht).2)
    (fun n hn x hx v => (hcont n hn x hx v).2) hbV z hz w hw hzw
  have hV := hTaylor D hD S hS hconv finiteSourceMapU (fun t ht => (hreg t ht).1)
    (fun n hn x hx v => (hcont n hn x hx v).1) hbU z hz w hw hzw
  let RU := fun r => finiteValueTailU w r-finiteValueTailU z r-
    fderiv ℝ (fun y => finiteValueTailU y r) z (w-z)
  let RV := fun r => finiteValueTailV w r-finiteValueTailV z r-
    fderiv ℝ (fun y => finiteValueTailV y r) z (w-z)
  let TU := fun r => negativeLogTail (finiteSourceMapV w) r-negativeLogTail (finiteSourceMapV z) r-
    fderiv ℝ (fun y => negativeLogTail (finiteSourceMapV y) r) z (w-z)
  let TV := fun r => negativeLogTail (finiteSourceMapU w) r-negativeLogTail (finiteSourceMapU z) r-
    fderiv ℝ (fun y => negativeLogTail (finiteSourceMapU y) r) z (w-z)
  have heq (r : ℝ) (hr : 1 ≤ r) : RU r = TU r ∧ RV r = TV r := by
    have hvz := hvalid z hz
    have hvw := hvalid w hw
    have hg := finite_actual_tail_integral_germ hvz.1 hvz.2.1 hvz.2.2.1 hvz.2.2.2 (zero_lt_one.trans_le hr)
    have hwg := finite_actual_tail_integral_germ hvw.1 hvw.2.1 hvw.2.2.1 hvw.2.2.2 (zero_lt_one.trans_le hr)
    constructor
    · dsimp [RU,TU,negativeLogTail]
      rw [hg.1.fderiv_eq,hg.1.eq_of_nhds,hwg.1.eq_of_nhds]
    · dsimp [RV,TV,negativeLogTail]
      rw [hg.2.1.fderiv_eq,hg.2.1.eq_of_nhds,hwg.2.1.eq_of_nhds]
  refine ⟨hU.1.congr (fun r hr => (heq r hr.le).1),
    hV.1.congr (fun r hr => (heq r hr.le).2),?_⟩
  intro r hr j hj
  have heU : RU =ᶠ[𝓝 r] TU := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (heq t ht.le).1
  have heV : RV =ᶠ[𝓝 r] TV := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (heq t ht.le).2
  change |iteratedDeriv j RU r|+|iteratedDeriv j RV r| ≤ _
  rw [heU.iteratedDeriv_eq j,heV.iteratedDeriv_eq j]
  nlinarith [hU.2 r hr j hj,hV.2 r hr j hj]

end RadialPower.Transport
