import TransportTailMixedParameter
import FiniteTailActualParameterJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

private theorem initial_slice_deriv {F : (ℝ×(ℝ×ℝ)) → ℝ} {z : ℝ×(ℝ×ℝ)}
    (hf : DifferentiableAt ℝ F z) :
    deriv (fun s => F (z.1,(z.2.1,s))) z.2.2 = fderiv ℝ F z (0,(0,1)) := by
  have hc : HasDerivAt (fun s : ℝ => (z.1,(z.2.1,s))) (0,(0,1)) z.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  exact (hf.hasFDerivAt.comp_hasDerivAt _ hc).deriv

/-- Mixed initial-parameter and radial derivatives of the literal finite
tails. The source hypotheses are supplied by the existing actual finite
family jet estimates on an enlarged open parameter rectangle. -/
theorem actual_tail_initial_two_jet_of_source_bounds {m : ℝ} (hm : 2 < m) :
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
      ∀ z ∈ S,
      let dU := fun r => deriv (fun s => finiteValueTailU (z.1,(z.2.1,s)) r) z.2.2
      let dV := fun r => deriv (fun s => finiteValueTailV (z.1,(z.2.1,s)) r) z.2.2
      ContDiffOn ℝ 2 dU (Ioi 1) ∧ ContDiffOn ℝ 2 dV (Ioi 1) ∧
      (∀ r ≥ 1,
        dU r = negativeLogTail (fun t => fderiv ℝ (fun y => finiteSourceMapV y t) z (0,(0,1))) r ∧
        dV r = negativeLogTail (fun t => fderiv ℝ (fun y => finiteSourceMapU y t) z (0,(0,1))) r) ∧
      ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j dU r|+|iteratedDeriv j dV r| ≤ C*D*r^(2-m-(j:ℝ)) := by
  obtain ⟨C,hC,hMixed⟩ := parameter_negativeLogTail_two_jet (H:=ℝ×(ℝ×ℝ)) hm
  obtain ⟨_T,_hT,hActual⟩ := actual_tail_parameter_jets_of_source_bounds hm
  refine ⟨2*C,by positivity,?_⟩
  intro D hD S hS hconv hvalid hreg hcont hb z hz
  have hregActual := hActual 1 D hD S hS hconv hvalid hreg hcont hb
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
  have hdir : ‖((0,(0,1)):ℝ×(ℝ×ℝ))‖ ≤ 1 := by norm_num [Prod.norm_def]
  have hU := hMixed D hD S hS hconv finiteSourceMapV (fun t ht => (hreg t ht).2)
    (fun n hn x hx v => (hcont n hn x hx v).2) hbV z hz (0,(0,1)) hdir
  have hV := hMixed D hD S hS hconv finiteSourceMapU (fun t ht => (hreg t ht).1)
    (fun n hn x hx v => (hcont n hn x hx v).1) hbU z hz (0,(0,1)) hdir
  let dU := fun r => deriv (fun s => finiteValueTailU (z.1,(z.2.1,s)) r) z.2.2
  let dV := fun r => deriv (fun s => finiteValueTailV (z.1,(z.2.1,s)) r) z.2.2
  have heq (r : ℝ) (hr : 1 ≤ r) :
      dU r = fderiv ℝ (fun y => negativeLogTail (finiteSourceMapV y) r) z (0,(0,1)) ∧
      dV r = fderiv ℝ (fun y => negativeLogTail (finiteSourceMapU y) r) z (0,(0,1)) := by
    have hregR := hregActual r hr z hz
    have hv := hvalid z hz
    have hgerm := finite_actual_tail_integral_germ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      (zero_lt_one.trans_le hr)
    constructor
    · dsimp [dU]
      rw [initial_slice_deriv (hregR.1.differentiableAt (by norm_num)),hgerm.1.fderiv_eq]
      rfl
    · dsimp [dV]
      rw [initial_slice_deriv (hregR.2.1.differentiableAt (by norm_num)),hgerm.2.1.fderiv_eq]
      rfl
  refine ⟨hU.2.1.congr (fun r hr => (heq r hr.le).1),
    hV.2.1.congr (fun r hr => (heq r hr.le).2),?_,?_⟩
  · intro r hr
    exact ⟨(heq r hr).1.trans (hU.1 r hr),(heq r hr).2.trans (hV.1 r hr)⟩
  · intro r hr j hj
    have heU : dU =ᶠ[𝓝 r] (fun r => fderiv ℝ (fun y => negativeLogTail (finiteSourceMapV y) r) z (0,(0,1))) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact (heq t ht.le).1
    have heV : dV =ᶠ[𝓝 r] (fun r => fderiv ℝ (fun y => negativeLogTail (finiteSourceMapU y) r) z (0,(0,1))) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact (heq t ht.le).2
    change |iteratedDeriv j dU r|+|iteratedDeriv j dV r| ≤ _
    rw [heU.iteratedDeriv_eq j,heV.iteratedDeriv_eq j]
    nlinarith [hU.2.2 r hr j hj,hV.2.2 r hr j hj]

end RadialPower.Transport
