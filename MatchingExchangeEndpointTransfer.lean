import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.MatchingExchange

theorem bounded_shape_correction_tendsto {s : ℝ→ℝ} {B : ℝ} (hB : 0≤B)
    (hs : ∀ᶠk:ℝ in atTop,|s k|≤B) :
    Tendsto (fun k:ℝ=>((k-1)*s k+(k+1)*(s k)^2/2)/k^2) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun k:ℝ=>(2*B+B^2)/k) atTop (𝓝 0))
  filter_upwards [hs,eventually_ge_atTop (1:ℝ)] with k hk hk1
  have hk0 : 0<k := by linarith
  have hs2 : (s k)^2≤B^2 := by nlinarith [sq_abs (s k),abs_nonneg (s k)]
  have ha : |(k-1)*s k+(k+1)*(s k)^2/2|≤k*(2*B+B^2) := by
    calc
      |(k-1)*s k+(k+1)*(s k)^2/2| ≤ |(k-1)*s k|+|(k+1)*(s k)^2/2| := abs_add_le _ _
      _ = (k-1)*|s k|+(k+1)*(s k)^2/2 := by
        rw [abs_mul,abs_of_nonneg (by linarith : 0≤k-1),
          abs_of_nonneg (show 0≤(k+1)*(s k)^2/2 by positivity)]
      _ ≤ (k-1)*B+(k+1)*B^2/2 := by gcongr
      _ ≤ k*(2*B+B^2) := by nlinarith [sq_nonneg B]
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hk0)]
  calc
    |(k-1)*s k+(k+1)*(s k)^2/2|/k^2 ≤ (k*(2*B+B^2))/k^2 :=
      div_le_div_of_nonneg_right ha (sq_nonneg k)
    _ = (2*B+B^2)/k := by field_simp

/-- Reciprocal identities transfer only the coefficient asymptotics. The
input bounds are coefficient bounds, with no joint finite-exponent claim. -/
theorem reciprocal_endpoint_coefficients
    (L T s : ℝ→ℝ) {c B C : ℝ} (hc : 0<c) (hB : 0≤B) (_hC : 0≤C)
    (hL : ∀k,0<k → L (1/k)=L k+s k/2)
    (hT : ∀k,0<k → T (1/k)= -k*T k+(k-1)*s k+(k+1)*(s k)^2/2)
    (hb : ∀ᶠk:ℝ in atTop,|s k|≤B)
    (hLb : ∀ᶠk:ℝ in atTop,|L k-k/2|≤C)
    (hTlim : Tendsto (fun k:ℝ=>T k/k) atTop (𝓝 (-2/c))) :
    (∀ᶠη:ℝ in 𝓝[>] (0:ℝ),|L η-1/(2*η)|≤C+B/2) ∧
    Tendsto (fun η:ℝ=>(c*η^2/2)*T η) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hLa : ∀ᶠk:ℝ in atTop,|L (1/k)-k/2|≤C+B/2 := by
    filter_upwards [hb,hLb,eventually_gt_atTop (0:ℝ)] with k hsk hLk hk
    rw [hL k hk]
    calc
      |L k+s k/2-k/2|=|(L k-k/2)+s k/2| := by congr 1;ring
      _ ≤ |L k-k/2|+|s k/2| := abs_add_le _ _
      _ ≤ C+B/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];gcongr
  have hTa : Tendsto (fun k:ℝ=>T (1/k)/k^2) atTop (𝓝 (2/c)) := by
    have hh := hTlim.neg.add (bounded_shape_correction_tendsto hB hb)
    have hhh : Tendsto (fun k:ℝ=> -(T k/k)+((k-1)*s k+(k+1)*(s k)^2/2)/k^2)
        atTop (𝓝 (2/c)) := by simpa only [neg_div,neg_neg,add_zero] using hh
    apply hhh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    rw [hT k hk]
    field_simp
    ring
  constructor
  · filter_upwards [tendsto_inv_nhdsGT_zero.eventually hLa,self_mem_nhdsWithin]
      with η hη hη0
    have hηpos : 0<η := hη0
    simpa only [one_div,inv_inv,inv_div,inv_mul_cancel₀ hηpos.ne',
      show η⁻¹/2=1/(2*η) by field_simp] using hη
  · have hh := (tendsto_const_nhds.mul (hTa.comp tendsto_inv_nhdsGT_zero) :
      Tendsto (fun η:ℝ=>(c/2)*(T (1/η⁻¹)/(η⁻¹)^2)) (𝓝[>] (0:ℝ)) (𝓝 ((c/2)*(2/c))))
    have hv : (c/2)*(2/c)=1 := by field_simp
    rw [hv] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hηpos : 0<η := hη
    simp only [one_div,inv_inv]
    field_simp

end RadialPower.MatchingExchange
