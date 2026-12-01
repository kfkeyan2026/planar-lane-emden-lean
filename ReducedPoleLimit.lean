import ReducedPoleFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem circlePoint_dist (ξ : E) {R : ℝ} (hR : 0≤R) (θ : ℝ) :
    dist (ξ+R • circleNormal θ) ξ=R := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hR,circleNormal_norm,mul_one]

/-- The pole-stress limit follows from local continuity of the regular
fields at the actual pole. No shrinking-circle average is assumed. -/
theorem circlePoleFlux_tendsto {ξ : E} {R₀ cu cv : ℝ} (hR₀ : 0<R₀)
    {U V : E→E} (hU : ContinuousOn U (Metric.ball ξ R₀))
    (hV : ContinuousOn V (Metric.ball ξ R₀)) :
    Tendsto (fun R=>circlePoleFlux R cu cv
      (fun θ=>U (ξ+R • circleNormal θ)) (fun θ=>V (ξ+R • circleNormal θ)))
      (𝓝[>] (0:ℝ)) (𝓝 ((-cu) • V ξ+(-cv) • U ξ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := |cu|+|cv|+1
  let δ : ℝ := min 1 ((ε/2)/C)
  let M : ℝ := ‖U ξ‖+‖V ξ‖+2
  let D : ℝ := 6*Real.pi*M^2+1
  have hC : 0<C := by dsimp [C]; positivity
  have hδ : 0<δ := lt_min (by norm_num) (div_pos (half_pos hε) hC)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδC : C*δ≤ε/2 := by
    exact (mul_comm C δ).trans_le ((le_div_iff₀ hC).mp (min_le_right _ _))
  have hδsmall : (|cu|+|cv|)*δ<ε/2 := by
    calc
      (|cu|+|cv|)*δ<C*δ := mul_lt_mul_of_pos_right (by dsimp [C]; linarith) hδ
      _≤ε/2 := hδC
  have hM : 0≤M := by dsimp [M]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hξ : ξ∈Metric.ball ξ R₀ := Metric.mem_ball_self hR₀
  obtain ⟨du,hdu,hu⟩ := Metric.continuousWithinAt_iff.mp (hU ξ hξ) δ hδ
  obtain ⟨dv,hdv,hv⟩ := Metric.continuousWithinAt_iff.mp (hV ξ hξ) δ hδ
  have heR : 0<(ε/2)/D := div_pos (half_pos hε) hD
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hdu),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hdv),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds heR)] with R hR hRR₀ hRdu hRdv hRD
  have hRp : 0<R := hR
  have hc (θ : ℝ) : ξ+R • circleNormal θ∈Metric.ball ξ R₀ := by
    rw [Metric.mem_ball,circlePoint_dist ξ hRp.le]
    exact hRR₀
  have huδ (θ : ℝ) : ‖U (ξ+R • circleNormal θ)-U ξ‖≤δ := by
    rw [← dist_eq_norm]
    exact (hu (hc θ) (by rw [circlePoint_dist ξ hRp.le]; exact hRdu)).le
  have hvδ (θ : ℝ) : ‖V (ξ+R • circleNormal θ)-V ξ‖≤δ := by
    rw [← dist_eq_norm]
    exact (hv (hc θ) (by rw [circlePoint_dist ξ hRp.le]; exact hRdv)).le
  have huM (θ : ℝ) : ‖U (ξ+R • circleNormal θ)‖≤M := by
    have hn := norm_add_le (U (ξ+R • circleNormal θ)-U ξ) (U ξ)
    rw [sub_add_cancel] at hn
    dsimp [M]
    linarith [huδ θ,norm_nonneg (V ξ)]
  have hvM (θ : ℝ) : ‖V (ξ+R • circleNormal θ)‖≤M := by
    have hn := norm_add_le (V (ξ+R • circleNormal θ)-V ξ) (V ξ)
    rw [sub_add_cancel] at hn
    dsimp [M]
    linarith [hvδ θ,norm_nonneg (U ξ)]
  have hUc : Continuous (fun θ=>U (ξ+R • circleNormal θ)) :=
    hU.comp_continuous (continuous_const.add (circleNormal_continuous.const_smul R)) hc
  have hVc : Continuous (fun θ=>V (ξ+R • circleNormal θ)) :=
    hV.comp_continuous (continuous_const.add (circleNormal_continuous.const_smul R)) hc
  have hb := circlePoleFlux_error_le (cu:=cu) (cv:=cv) hRp hM hUc hVc (U ξ) (V ξ) huδ hvδ huM hvM
  have hRD' : R*D<ε/2 := (lt_div_iff₀ hD).mp hRD
  have htail : 6*Real.pi*R*M^2<ε/2 := by
    dsimp [D] at hRD'
    nlinarith
  rw [dist_eq_norm]
  exact hb.trans_lt (by linarith)

end RadialPower.ReducedEquations
