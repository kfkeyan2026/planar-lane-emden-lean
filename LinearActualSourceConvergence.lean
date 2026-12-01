import LinearRescaledRightHandSide
import LinearGrowingPhysicalCompactness
import LinearProjectedPotentialConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual star-controlled source and actual multiplier sum vanish after
physical rescaling. Containment of each fixed ball is derived from the true
interior geometry and shrinking scales; the rescaled error is not an input. -/
theorem actual_rescaled_sources_tendsto_zero {N:ℕ} {Ω:Set E}
    (hb:Bornology.IsBounded Ω) {ρ H σ B κ₀:ℝ} (hρ:0<ρ)
    (hσ:0≤2+σ) (hσ2:σ≤2) {χ:ℝ→ℝ} (hχ:∀r,|χ r|≤B)
    (p κ:ℕ→ℝ) (hp:Tendsto p atTop atTop) (hκ:Tendsto κ atTop (𝓝 κ₀))
    (hκ₀:0<κ₀) (hpn:∀n,0≤p n) (hκn:∀n,0<κ n)
    (ξ:ℕ→Fin N→E) (z:ℕ→Fin N→ℝ×ℝ) (c:ℕ→Fin N×Fin 2→ℝ)
    (f g:ℕ→E→ℝ) (hf:∀n,ContinuousOn (f n) (closure Ω))
    (hg:∀n,ContinuousOn (g n) (closure Ω))
    (hz:∀n j,|(z n j).1|≤H) (i:Fin N)
    (hi:∀n,ball (ξ n i) ρ⊆Ω)
    (hstar:Tendsto (fun n=>
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n))
      atTop (𝓝 0))
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0)) (R:ℝ) :
    let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
    TendstoUniformlyOn (fun n y=>(δ n)^2*
      (f n (ξ n i+δ n•y)+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) (ξ n i+δ n•y)))
      (fun _=>0) atTop (closedBall 0 R) ∧
    TendstoUniformlyOn (fun n y=>(δ n)^2*
      (g n (ξ n i+δ n•y)+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) (ξ n i+δ n•y)))
      (fun _=>0) atTop (closedBall 0 R) := by
  dsimp only
  let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
  let S:=fun n=>
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n)
  let b:=fun n=>(Real.exp (2*H)+N*Real.exp (4*H))*(S n+512*B*(∑j,|c n j|))
  have hbl:Tendsto b atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hstar.add (hc.const_mul (512*B))).const_mul
      (Real.exp (2*H)+N*Real.exp (4*H))
  have hd:Tendsto δ atTop (𝓝 0) := matching_scale_tendsto hp hκ hκ₀ (fun n=>hz n i)
  have hmap:=shrinking_scale_eventually_maps_ball hρ (fun _=>Real.exp_pos _) hd hi R
  have hbound:∀ᶠn in atTop,∀y∈closedBall (0:E) R,
      |(δ n)^2*(f n (ξ n i+δ n•y)+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) (ξ n i+δ n•y))|+
      |(δ n)^2*(g n (ξ n i+δ n•y)+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) (ξ n i+δ n•y))|≤b n := by
    filter_upwards [hmap] with n hn y hy
    have hh:=actual_rescaled_linear_source_bound hb (hpn n) (hκn n) hσ hσ2 hχ
      (fun j=>(z n j).1) (hz n) (ξ n) (c n) (hf n) (hg n) i _ (hn hy)
    simpa only [matchedMultiplierSource,abs_mul,abs_of_nonneg (sq_nonneg (δ n)),←mul_add,δ,b,S] using hh
  constructor <;> apply Metric.tendstoUniformlyOn_iff.mpr <;> intro ε hε
  · filter_upwards [hbound,hbl.eventually (Iio_mem_nhds hε)] with n hn he y hy
    rw [Real.dist_eq,zero_sub,abs_neg]
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (hn y hy)).trans_lt he
  · filter_upwards [hbound,hbl.eventually (Iio_mem_nhds hε)] with n hn he y hy
    rw [Real.dist_eq,zero_sub,abs_neg]
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (hn y hy)).trans_lt he

end RadialPower.LinearInverse
