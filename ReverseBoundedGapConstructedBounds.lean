import ReverseBoundedGapSequence
import LinearActualAmplitudeLimits
import BoundedGapOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RadialPower.ReverseBoundedGap
open ProjectionCell ProjectedLinear BoundedGap

/-- Uniform first-order closeness of the literal two matching amplitudes.
Only the true bounded matching offset and signed exponent gap are used. -/
theorem actual_matching_amplitude_gap {H Θ : ℝ} (hH : 0≤H) (hΘ : 0≤Θ) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ ell : ℝ,
      P≤p → κ∈Icc (1/2:ℝ) (3/2) → |ell|≤H → |κ*p-p|≤Θ →
      p*|amplitudeU p (κ*p) (p*concentrationRate κ+ell)-
          amplitudeV p (κ*p) (p*concentrationRate κ+ell)|≤C := by
  obtain ⟨P,hP,hamp⟩ := actual_amplitudes_uniform_limit
    (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)≤3/2 by norm_num) hH
    (1/4) (by norm_num)
  let M := Real.exp 1+1
  let L := 2*(M+1)
  refine ⟨P,M*(1+Θ*L)+1,hP,by dsimp [M,L]; positivity,?_⟩
  intro p κ ell hp hκ hell hgap
  obtain ⟨hp2,hq2,he⟩ := hamp p κ ell hp hκ hell
  let A := amplitudeU p (κ*p) (p*concentrationRate κ+ell)
  let B := amplitudeV p (κ*p) (p*concentrationRate κ+ell)
  have hp0 : 0<p := by linarith
  have hk0 : 0<κ := by linarith [hκ.1]
  have hu0 : 1≤Real.exp (1/(1+κ)) := Real.one_le_exp (by positivity)
  have hv0 : 1≤Real.exp (κ/(1+κ)) := Real.one_le_exp (by positivity)
  have hu1 : Real.exp (1/(1+κ))≤Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hv1 : Real.exp (κ/(1+κ))≤Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  change |A-Real.exp (1/(1+κ))|+|B-Real.exp (κ/(1+κ))|≤1/4 at he
  have hAl : (1/2:ℝ)≤A := by
    linarith [neg_abs_le (A-Real.exp (1/(1+κ))),abs_nonneg (B-Real.exp (κ/(1+κ)))]
  have hBl : (1/2:ℝ)≤B := by
    linarith [neg_abs_le (B-Real.exp (κ/(1+κ))),abs_nonneg (A-Real.exp (1/(1+κ)))]
  have hAM : A≤M := by
    dsimp [M]
    linarith [le_abs_self (A-Real.exp (1/(1+κ))),abs_nonneg (B-Real.exp (κ/(1+κ)))]
  have hBM : B≤M := by
    dsimp [M]
    linarith [le_abs_self (B-Real.exp (κ/(1+κ))),abs_nonneg (A-Real.exp (1/(1+κ)))]
  have hA0 : 0<A := by linarith
  have hB0 : 0<B := by linarith
  have hLA : |Real.log A|≤L := by
    have hh := log_lipschitz_lower (show (0:ℝ)<1/2 by norm_num) hAl
      (show (1/2:ℝ)≤1 by norm_num)
    rw [Real.log_one,sub_zero] at hh
    have ha : |A-1|≤M+1 := abs_le.mpr ⟨by linarith,by linarith⟩
    dsimp [L]
    linarith
  have hLR : |Real.log κ|≤1 := by
    have hh := log_lipschitz_lower (show (0:ℝ)<1/2 by norm_num) hκ.1
      (show (1/2:ℝ)≤1 by norm_num)
    rw [Real.log_one,sub_zero] at hh
    have ha : |κ-1|≤1/2 := abs_le.mpr ⟨by linarith [hκ.1],by linarith [hκ.2]⟩
    linarith
  have hbal := actual_amplitude_balances (show 1<p by linarith)
    (show 1<κ*p by linarith) (p*concentrationRate κ+ell)
  have hid := exact_prefactor_gap_identity hp0 (show 0<κ*p by positivity)
    (Real.exp_pos (-(p*concentrationRate κ+ell))) hA0 hB0 hbal.2.2.1 hbal.2.2.2
  have hr : κ*p/p=κ := mul_div_cancel_right₀ κ hp0.ne'
  have hh := height_bound_of_gap_bound (show 1≤p by linarith) hA0 hB0 hAM hBM
    hΘ (show (0:ℝ)≤1 by norm_num) (show 0≤L by dsimp [L,M]; positivity)
    hgap hLA (by simpa only [hr] using hLR) hid
  exact hh.trans (by linarith)

/-- The two genuine whole-core height expansions have a common logarithmic
term. Its cancellation yields a uniform first-order gap. -/
theorem core_heights_gap_from_expansions {Θ C : ℝ} (hΘ : 0≤Θ) (hC : 0≤C) :
    ∃ P B : ℝ,0<P ∧ 0<B ∧ ∀ p θ t U V : ℝ,P≤p → |θ|≤Θ →
      |U/Real.exp (1/2)-(1+(t-θ/4)/p)|+
        |V/Real.exp (1/2)-(1+(t+θ/4)/p)|≤C*(Real.log p)^2/p^2 →
      p*|U-V|≤B := by
  have hl : Tendsto (fun p:ℝ=>(Real.log p)^2/p) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero)
  obtain ⟨P,hP⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max P 1,Real.exp (1/2)*(C+Θ/2)+1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),by positivity,?_⟩
  intro p θ t U V hp hθ he
  have hp1 : 1≤p := (le_max_right _ _).trans hp
  have hp0 : 0<p := by linarith
  have hlog : (Real.log p)^2/p≤1 := (hP p ((le_max_left _ _).trans hp)).le
  let e := Real.exp (1/2:ℝ)
  have he0 : 0<e := Real.exp_pos _
  let a := U/e-(1+(t-θ/4)/p)
  let b := V/e-(1+(t+θ/4)/p)
  have hid : U-V=e*(a-b-θ/(2*p)) := by
    dsimp [a,b]
    field_simp
    ring
  have hnorm : |U-V|≤e*(C*(Real.log p)^2/p^2+Θ/(2*p)) := by
    rw [hid,abs_mul,abs_of_pos he0]
    apply mul_le_mul_of_nonneg_left _ he0.le
    calc
      |a-b-θ/(2*p)|≤|a-b|+|θ/(2*p)| := abs_sub _ _
      _≤(|a|+|b|)+|θ|/(2*p) := by
        rw [abs_div,abs_of_pos (by positivity : 0<2*p)]
        linarith [abs_sub a b]
      _≤C*(Real.log p)^2/p^2+Θ/(2*p) :=
        add_le_add he (div_le_div_of_nonneg_right hθ (by positivity))
  have hc := mul_le_mul_of_nonneg_left hlog hC
  calc
    p*|U-V|≤p*(e*(C*(Real.log p)^2/p^2+Θ/(2*p))) :=
      mul_le_mul_of_nonneg_left hnorm hp0.le
    _=e*(C*((Real.log p)^2/p)+Θ/2) := by field_simp
    _≤e*(C+Θ/2) := mul_le_mul_of_nonneg_left (by linarith) he0.le
    _≤_ := by dsimp [e]; linarith

end RadialPower.ReverseBoundedGap
