import TransportActualMovingTail

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

def originalLogTailPair (p κ s r : ℝ) : ℝ × ℝ :=
  (∫ t in Ioi r, t*Real.log (t/r)*finiteSourceMapV (1/p,(κ,s)) t,
   ∫ t in Ioi r, t*Real.log (t/r)*finiteSourceMapU (1/p,(κ,s)) t)

def originalMassTailPair (p κ s r : ℝ) : ℝ × ℝ :=
  (∫ t in Ioi r, t*finiteSourceMapV (1/p,(κ,s)) t,
   ∫ t in Ioi r, t*finiteSourceMapU (1/p,(κ,s)) t)

/-- These are the literal integrals of the actual finite-IVP source. -/
theorem original_tail_integral_pairs {p κ s r : ℝ}
    (hp : 1 < p) (hq : 1 < κ*p) (hs : -(κ*p) < s) (hr : 0 < r) :
    (originalValueTailU (p,(κ,s)) r,originalValueTailV (p,(κ,s)) r) =
      -originalLogTailPair p κ s r ∧
    (originalRadialTailU (p,(κ,s)) r,originalRadialTailV (p,(κ,s)) r) =
      r⁻¹ • originalMassTailPair p κ s r := by
  have hp' : 1 < 1/(1/p) := by simpa using hp
  have hq' : 1 < κ/(1/p) := by simpa [div_div] using hq
  have hs' : -(κ/(1/p)) < s := by simpa [div_div] using hs
  have hi := finite_actual_tail_integral_identities
    (z := (1/p,(κ,s))) (one_div_pos.mpr (zero_lt_one.trans hp)) hp' hq' hs' hr
  have hu := hi.2.2.2.2.1
  have hv := hi.2.2.2.2.2.1
  have hdu := hi.2.2.2.2.2.2.1
  have hdv := hi.2.2.2.2.2.2.2
  have hz : TailOriginalCoordinates.originalToReciprocal (p,(κ,s)) = (1/p,(κ,s)) := by
    simp only [TailOriginalCoordinates.originalToReciprocal,one_div]
  constructor
  · simp only [originalValueTailU,originalValueTailV,hz,originalLogTailPair,Prod.neg_mk,hu,hv]
  · simp only [originalRadialTailU,originalRadialTailV,hz,originalMassTailPair,Prod.smul_mk,
      smul_eq_mul]
    rw [hdu,hdv]
    congr 1 <;> ring

/-- The moving logarithmic kernel contributes the negative mass-tail term;
it does not disappear when the endpoint logarithm is zero. -/
theorem ExpansionParameterInterval.uniform_moving_log_tail_identity
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
    ∀ σ r : ℝ → ℝ, ∀ σ' γ : ℝ,
      σ 0 = s → HasDerivAt σ σ' 0 → HasDerivAt r (γ*r 0) 0 → 0 < r 0 →
      HasDerivAt (fun t => originalLogTailPair p κ (σ t) (r t))
        (-γ • originalMassTailPair p κ s (r 0) +
          σ' • deriv (fun τ => originalLogTailPair p κ τ (r 0)) s) 0 := by
  obtain ⟨P₀,hP₀,hmove⟩ := ExpansionParameterInterval.uniform_actual_moving_value_tail hJ hk₀
  obtain ⟨P₁,hP₁,hcut⟩ := expansion_uniform_power_cutoff hk₀ (by norm_num : (0:ℝ)<1) l
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp κ hκ s hs σ r σ' γ hσ0 hσ hr hr0
  obtain ⟨hp1,hq1,_hρ,_hqρ,hstart⟩ := hcut p κ s ((le_max_right _ _).trans hp) hκ.1 hs.1
  have hder := hmove p ((le_max_left _ _).trans hp) κ hκ s hs σ r σ' (γ*r 0) hσ0 hσ hr hr0
  have hnearS : ∀ᶠ t in 𝓝 (0:ℝ), -(κ*p) < σ t :=
    hσ.continuousAt.eventually (Ioi_mem_nhds (by simpa only [hσ0] using hstart))
  have hnearR : ∀ᶠ t in 𝓝 (0:ℝ), 0 < r t := hr.continuousAt.eventually (Ioi_mem_nhds hr0)
  have he : (fun t => -(originalValueTailU (p,(κ,σ t)) (r t),
      originalValueTailV (p,(κ,σ t)) (r t))) =ᶠ[𝓝 (0:ℝ)]
      (fun t => originalLogTailPair p κ (σ t) (r t)) := by
    filter_upwards [hnearS,hnearR] with t ht htR
    rw [(original_tail_integral_pairs hp1 hq1 ht htR).1,neg_neg]
  have heS : (fun τ => (originalValueTailU (p,(κ,τ)) (r 0),
      originalValueTailV (p,(κ,τ)) (r 0))) =ᶠ[𝓝 s]
      (fun τ => -originalLogTailPair p κ τ (r 0)) := by
    filter_upwards [Ioi_mem_nhds hstart] with τ hτ
    exact (original_tail_integral_pairs hp1 hq1 hτ hr0).1
  have hrad := (original_tail_integral_pairs hp1 hq1 hstart hr0).2
  have hh := hder.neg.congr_of_eventuallyEq he.symm
  have hdS := heS.deriv_eq
  change deriv (fun τ => (originalValueTailU (p,(κ,τ)) (r 0),
      originalValueTailV (p,(κ,τ)) (r 0))) s =
      deriv (-(fun τ => originalLogTailPair p κ τ (r 0))) s at hdS
  rw [deriv.neg] at hdS
  rw [hrad,hdS] at hh
  apply hh.congr_deriv
  simp only [smul_smul,neg_add_rev,smul_neg,neg_neg,neg_smul]
  have heγ : γ*r 0*(r 0)⁻¹ = γ := by field_simp [hr0.ne']
  rw [heγ]
  abel

end RadialPower.Transport
