import FiniteTailActualGerm
import FiniteTailParameterPowerBounds
import FiniteTailGermJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Apply the genuine differentiated tail integrals to the actual finite
profile and actual radial derivative remainders on an open parameter domain. -/
theorem actual_tail_parameter_jets_of_source_bounds {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ D : ℝ, 0 ≤ D →
    ∀ S : Set (ℝ×(ℝ×ℝ)), IsOpen S → Convex ℝ S →
    (∀ z ∈ S, 0 < z.1 ∧ 1 < 1/z.1 ∧ 1 < z.2.1/z.1 ∧ -(z.2.1/z.1) < z.2.2) →
    (∀ t ≥ 1, ContDiffOn ℝ (N+1) (fun z => finiteSourceMapU z t) S ∧
      ContDiffOn ℝ (N+1) (fun z => finiteSourceMapV z t) S) →
    (∀ n ≤ N, ∀ z ∈ S, ∀ v,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) z v) (Ici 1) ∧
      ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) z v) (Ici 1)) →
    (∀ n ≤ N+1, ∀ t ≥ 1, ∀ z ∈ S,
      ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) z‖+
        ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) z‖ ≤ D*t^(-m)) →
    ∀ r ≥ 1, ∀ z ∈ S,
      ContDiffAt ℝ N (fun y => finiteValueTailU y r) z ∧
      ContDiffAt ℝ N (fun y => finiteValueTailV y r) z ∧
      ContDiffAt ℝ N (fun y => finiteRadialTailU y r) z ∧
      ContDiffAt ℝ N (fun y => finiteRadialTailV y r) z ∧
      ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => finiteValueTailU y r) z‖+
        ‖iteratedFDeriv ℝ n (fun y => finiteValueTailV y r) z‖ ≤ C*D*r^(2-m) ∧
      ‖iteratedFDeriv ℝ n (fun y => finiteRadialTailU y r) z‖+
        ‖iteratedFDeriv ℝ n (fun y => finiteRadialTailV y r) z‖ ≤ C*D*r^(1-m) := by
  obtain ⟨K,hK,hkernel⟩ := parameter_tail_power_jets (H := ℝ×(ℝ×ℝ)) (E := ℝ) hm
  refine ⟨2*K,by positivity,?_⟩
  intro N D hD S hS hconv hvalid hreg hcont hbound r hr z hz
  have hbU : ∀ n ≤ N+1, ∀ t ≥ 1, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) x‖ ≤ D*t^(-m) := by
    intro n hn t ht x hx
    have hh := hbound n hn t ht x hx
    linarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) x)]
  have hbV : ∀ n ≤ N+1, ∀ t ≥ 1, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapV y t) x‖ ≤ D*t^(-m) := by
    intro n hn t ht x hx
    have hh := hbound n hn t ht x hx
    linarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => finiteSourceMapU y t) x)]
  have hu := hkernel N D hD S hS hconv finiteSourceMapU
    (fun t ht => (hreg t ht).1) (fun n hn x hx v => (hcont n hn x hx v).1) hbU r hr
  have hv := hkernel N D hD S hS hconv finiteSourceMapV
    (fun t ht => (hreg t ht).2) (fun n hn x hx v => (hcont n hn x hx v).2) hbV r hr
  have hlogU := hu (fun t => t*Real.log (t/r)) (Or.inl rfl)
  have hlogV := hv (fun t => t*Real.log (t/r)) (Or.inl rfl)
  have hmassU := hu (fun t => t) (Or.inr rfl)
  have hmassV := hv (fun t => t) (Or.inr rfl)
  simp only [smul_eq_mul] at hlogU hlogV hmassU hmassV
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hzv := hvalid z hz
  have he := finite_actual_tail_integral_germ hzv.1 hzv.2.1 hzv.2.2.1 hzv.2.2.2 hr0
  have hVU := neg_germ_parameter_jets ((hlogV.1 z hz).contDiffAt (hS.mem_nhds hz)) he.1
  have hVV := neg_germ_parameter_jets ((hlogU.1 z hz).contDiffAt (hS.mem_nhds hz)) he.2.1
  have hDU := div_germ_parameter_jets hr0 ((hmassV.1 z hz).contDiffAt (hS.mem_nhds hz)) he.2.2.1
  have hDV := div_germ_parameter_jets hr0 ((hmassU.1 z hz).contDiffAt (hS.mem_nhds hz)) he.2.2.2
  refine ⟨hVU.1,hVV.1,hDU.1,hDV.1,?_⟩
  intro n hn
  constructor
  · rw [hVU.2 n hn,hVV.2 n hn]
    have ha := (hlogV.2 n hn z hz).2
    have hb := (hlogU.2 n hn z hz).2
    nlinarith
  · rw [hDU.2 n hn,hDV.2 n hn,←add_div]
    have hsum :
        ‖iteratedFDeriv ℝ n (fun y => ∫ t in Ioi r,t*finiteSourceMapV y t) z‖+
          ‖iteratedFDeriv ℝ n (fun y => ∫ t in Ioi r,t*finiteSourceMapU y t) z‖ ≤ 2*K*D*r^(2-m) := by
      have ha := (hmassV.2 n hn z hz).2
      have hb := (hmassU.2 n hn z hz).2
      nlinarith
    calc
      _ ≤ (2*K*D*r^(2-m))/r := div_le_div_of_nonneg_right hsum hr0.le
      _ = (2*K)*D*r^(1-m) := by
        rw [show 1-m=(2-m)-1 by ring,Real.rpow_sub_one hr0.ne']
        ring

end RadialPower

#print axioms RadialPower.actual_tail_parameter_jets_of_source_bounds
