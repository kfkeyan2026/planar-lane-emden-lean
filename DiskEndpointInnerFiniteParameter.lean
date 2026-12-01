import DiskEndpointInnerActualTail
import DiskEndpointInnerCompactLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

theorem actual_finite_height_ge_e (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {H : ℝ} (hN : Tendsto (fun n => centerN (z n)) atTop (𝓝 H)) : Real.exp 1 ≤ H := by
  by_contra hn
  have hHe := lt_of_not_ge hn
  let c := (H+Real.exp 1)/2
  have hcH : H < c := by dsimp [c]; linarith
  have hce : c < Real.exp 1 := by dsimp [c]; linarith
  obtain ⟨n,hlo,hhi⟩ := ((actual_centerN_eventually_lower z hp hq hr hce).and
    (hN.eventually (gt_mem_nhds hcH))).exists
  linarith

/-- Identification of any actual convergent parameter subsequence at a
finite height. Its positive mass excludes the zero parameter internally. -/
theorem actual_finite_parameter_identification (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {H σ : ℝ} (hN : Tendsto (fun n => centerN (z n)) atTop (𝓝 H))
    (hσ : 0 ≤ σ) (ht : Tendsto (fun n => centralTau (z n)) atTop (𝓝 σ))
    (b : EndpointRadial.Solution σ) :
    0 < σ ∧ EndpointRadial.massB b=ENNReal.ofReal (2*Real.exp 1/H) ∧
      σ*(∫r in Ioi 0,r*Real.exp (b.z r))=2*Real.exp 1/H := by
  have hH : 0 < H := (Real.exp_pos 1).trans_le (actual_finite_height_ge_e z hp hq hr hN)
  have hBlim : Tendsto (fun n => centralTau (z n)*centralJ (z n))
      atTop (𝓝 (2*Real.exp 1/H)) := by
    apply (((actual_central_endpoint_inputs z hp hq hr).2.2.1).div hN hH.ne').congr
    intro n
    exact (actual_central_fluxes (z n)).2.symm
  have hJ := (actual_central_moments_tendsto z hp hq hr hσ ht b).1
  have he := tendsto_nhds_unique (ht.mul hJ) hBlim
  have hpos : 0 < 2*Real.exp 1/H := by positivity
  have hσpos : 0 < σ := by
    by_contra hn
    have hz : σ=0 := by linarith
    have hprod := congrArg (fun t : ℝ => t*(∫r in Ioi 0,r*Real.exp (b.z r))) hz
    simp only [zero_mul] at hprod
    linarith only [he,hprod,hpos]
  have hB := actual_limit_massB_le_two z hp hq hr hσ ht b
  have hi := (EndpointRadial.massB_ne_top_iff b hσpos).1 (ne_of_lt (hB.trans_lt (by norm_num)))
  refine ⟨hσpos,?_,he⟩
  rw [EndpointRadial.massB_eq_integral b hσpos hi]
  have hi_eq : (∫r in Ioi 0,r*(σ*Real.exp (b.z r)))=
      σ*(∫r in Ioi 0,r*Real.exp (b.z r)) := by
    rw [←integral_const_mul]
    congr 1
    funext r
    ring
  rw [hi_eq,he]

/-- Finite actual height gives convergence of the whole central-parameter
path to the uniquely identified positive endpoint parameter. -/
theorem actual_finite_parameter_limit (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {H : ℝ} (hN : Tendsto (fun n => centerN (z n)) atTop (𝓝 H)) :
    ∃σ : ℝ,∃hσ : 0 < σ,
      EndpointRadial.massB (EndpointRadial.globalSolution σ hσ.le)=ENNReal.ofReal (2*Real.exp 1/H) ∧
      Tendsto (fun n => centralTau (z n)) atTop (𝓝 σ) := by
  have hbounded : ∀ᶠn in atTop,centralTau (z n)∈Icc 0 8 :=
    (actual_central_tau_eventually_bounded z hp hq hr).mono fun _ hn => ⟨hn.1.le,hn.2.le⟩
  obtain ⟨σ,hσ,j,hj,ht⟩ := isCompact_Icc.tendsto_subseq' hbounded.frequently
  let b := EndpointRadial.globalSolution σ hσ.1
  have hid := actual_finite_parameter_identification (z ∘ j) (hp.comp hj.tendsto_atTop)
    (hq.comp hj.tendsto_atTop) (hr.comp hj.tendsto_atTop) (hN.comp hj.tendsto_atTop) hσ.1 ht b
  refine ⟨σ,hid.1,hid.2.1,?_⟩
  apply compact_parameter_tendsto hbounded
  intro k hk γ hγ hγlim
  let c := EndpointRadial.globalSolution γ hγ.1
  have hic := actual_finite_parameter_identification (z ∘ k) (hp.comp hk) (hq.comp hk)
    (hr.comp hk) (hN.comp hk) hγ.1 hγlim c
  have hH : 0 < H := (Real.exp_pos 1).trans_le (actual_finite_height_ge_e z hp hq hr hN)
  apply EndpointRadial.positive_finite_massB_injective c b hγ.1 hσ.1
  · rw [hic.2.1]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  · rw [hic.2.1]
    exact ENNReal.ofReal_ne_top
  · rw [hic.2.1,hid.2.1]

end DiskEndpointInner
