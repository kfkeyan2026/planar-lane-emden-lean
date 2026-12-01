import LinearAmplitudeLogLimits
import LinearAmplitudeExpTransfer
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.ProjectedLinear
open ProjectionCell

/-- A genuine common quantitative error for the explicitly defined matching
amplitudes, with bounded offsets and a compact positive ratio interval. -/
theorem actual_amplitudes_uniform_log_rate {k0 k1 E : ℝ}
    (hk0 : 0<k0) (hk : k0≤k1) (hE : 0≤E) :
    ∃ P D : ℝ,0<P ∧ 0<D ∧ ∀ p κ ell : ℝ,
      P≤p → κ∈Icc k0 k1 → |ell|≤E →
      2≤p ∧ 2≤κ*p ∧
      |amplitudeU p (κ*p) (p*concentrationRate κ+ell)-Real.exp (1/(1+κ))|+
        |amplitudeV p (κ*p) (p*concentrationRate κ+ell)-Real.exp (κ/(1+κ))|
        ≤D*(1+Real.log p)/p := by
  obtain ⟨P0,C,hP0,hC,hlog⟩ := explicit_amplitude_log_errors_uniform hk0 hk hE
  have hlim : Tendsto (fun p : ℝ=>C*(1+Real.log p)/p) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul C
  obtain ⟨P1,hP1⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max P0 P1,4*Real.exp 1*C,hP0.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ ell hp hκ hell
  have hp0 : P0≤p := (le_max_left _ _).trans hp
  have hp1 : P1≤p := (le_max_right _ _).trans hp
  obtain ⟨hp2,hkp2,hU,hV⟩ := hlog p κ ell hp0 hκ hell
  have hκ0 : 0<κ := hk0.trans_le hκ.1
  have hd : 0<1+κ := by positivity
  have ha : 1/(1+κ)≤1 := (div_le_one hd).mpr (by linarith)
  have hb : κ/(1+κ)≤1 := (div_le_one hd).mpr (by linarith)
  have hs : C*(1+Real.log p)/p≤1 := (hP1 p hp1).le
  have hu := exp_error_of_log_error ha hU hs
  have hv := exp_error_of_log_error hb hV hs
  refine ⟨hp2,hkp2,?_⟩
  change |Real.exp _-Real.exp (1/(1+κ))|+|Real.exp _-Real.exp (κ/(1+κ))|≤_
  dsimp only [concentrationRate] at *
  calc
    _ ≤ 2*Real.exp 1*(C*(1+Real.log p)/p)+2*Real.exp 1*(C*(1+Real.log p)/p) :=
      add_le_add hu hv
    _ = _ := by ring

/-- The requested uniform p-to-infinity limit. The cutoff is chosen before
all p, all ratios and all bounded offsets, not separately at each ratio. -/
theorem actual_amplitudes_uniform_limit {k0 k1 E : ℝ}
    (hk0 : 0<k0) (hk : k0≤k1) (hE : 0≤E) :
    ∀ ε : ℝ,0<ε → ∃ P : ℝ,0<P ∧ ∀ p κ ell : ℝ,
      P≤p → κ∈Icc k0 k1 → |ell|≤E →
      2≤p ∧ 2≤κ*p ∧
      |amplitudeU p (κ*p) (p*concentrationRate κ+ell)-Real.exp (1/(1+κ))|+
        |amplitudeV p (κ*p) (p*concentrationRate κ+ell)-Real.exp (κ/(1+κ))|≤ε := by
  obtain ⟨P0,D,hP0,_hD,hbound⟩ := actual_amplitudes_uniform_log_rate hk0 hk hE
  intro ε hε
  have hlim : Tendsto (fun p : ℝ=>D*(1+Real.log p)/p) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul D
  obtain ⟨P1,hP1⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max P0 P1,hP0.trans_le (le_max_left _ _),?_⟩
  intro p κ ell hp hκ hell
  obtain ⟨hp2,hkp2,hb⟩ := hbound p κ ell ((le_max_left _ _).trans hp) hκ hell
  exact ⟨hp2,hkp2,hb.trans (hP1 p ((le_max_right _ _).trans hp)).le⟩

/-- Actual physical translation coefficients A/κ and B have the manuscript
limits, uniformly on the same compact ratio/offset set. -/
theorem actual_translation_coefficients_uniform_limit {k0 k1 E : ℝ}
    (hk0 : 0<k0) (hk : k0≤k1) (hE : 0≤E) :
    ∀ ε : ℝ,0<ε → ∃ P : ℝ,0<P ∧ ∀ p κ ell : ℝ,
      P≤p → κ∈Icc k0 k1 → |ell|≤E →
      2≤p ∧ 2≤κ*p ∧
      |amplitudeU p (κ*p) (p*concentrationRate κ+ell)/κ-Real.exp (1/(1+κ))/κ|+
        |amplitudeV p (κ*p) (p*concentrationRate κ+ell)-Real.exp (κ/(1+κ))|≤ε := by
  intro ε hε
  let B : ℝ := 1+1/k0
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨P,hP,hbound⟩ := actual_amplitudes_uniform_limit hk0 hk hE (ε/B) (div_pos hε hB)
  refine ⟨P,hP,?_⟩
  intro p κ ell hp hκ hell
  obtain ⟨hp2,hkp2,hb⟩ := hbound p κ ell hp hκ hell
  have hκ0 : 0<κ := hk0.trans_le hκ.1
  let a := |amplitudeU p (κ*p) (p*concentrationRate κ+ell)-Real.exp (1/(1+κ))|
  let b := |amplitudeV p (κ*p) (p*concentrationRate κ+ell)-Real.exp (κ/(1+κ))|
  have ha : 0≤a := abs_nonneg _
  have hbn : 0≤b := abs_nonneg _
  have hdiv : a/κ≤a/k0 := div_le_div_of_nonneg_left ha hk0 hκ.1
  have hscale : a/k0+b≤B*(a+b) := by
    dsimp [B]
    have hnn : 0≤b/k0 := div_nonneg hbn hk0.le
    rw [mul_add,add_mul]
    nlinarith [show (1/k0)*a=a/k0 by ring,show (1/k0)*b=b/k0 by ring]
  refine ⟨hp2,hkp2,?_⟩
  rw [←sub_div,abs_div,abs_of_pos hκ0]
  change a/κ+b≤ε
  calc
    a/κ+b ≤ a/k0+b := add_le_add hdiv le_rfl
    _ ≤ B*(a+b) := hscale
    _ ≤ B*(ε/B) := mul_le_mul_of_nonneg_left hb hB.le
    _ = ε := mul_div_cancel₀ ε hB.ne'

end RadialPower.ProjectedLinear
