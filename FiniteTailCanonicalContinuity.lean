import FiniteTailReciprocalContinuity
import FiniteTailSourceIdentification
import FiniteTailAbsoluteCoordinates
import FiniteTailCompactProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem finiteSourceMap_eventually_directional_continuity
    (family : ∀ s, RadialShooting.Solution s) {s κ : ℝ}
    (hs : s ∈ finiteMassParameters family) (hκ : 0 < κ) (N : ℕ) :
    ∀ᶠ z : ℝ×(ℝ×ℝ) in 𝓝 (0,(κ,s)), 0 < z.1 →
      ∀ n ≤ N, ∀ v : Fin n → ℝ×(ℝ×ℝ),
      ContinuousOn (fun r => iteratedFDeriv ℝ n (fun y => finiteSourceMapU y r) z v) (Ici 0) ∧
      ContinuousOn (fun r => iteratedFDeriv ℝ n (fun y => finiteSourceMapV y r) z v) (Ici 0) := by
  obtain ⟨δ,b,hδ,hb,hgerm⟩ := finiteSourceMap_matches_reciprocal_germ family hs hκ
  obtain ⟨C,hC,hcoords⟩ := (family s).absolute_reciprocal_coordinates_uniform_jets hs hκ N
  have hq : ContinuousAt (fun z : ℝ×(ℝ×ℝ) => (N:ℝ)*(z.1/z.2.1)) (0,(κ,s)) :=
    continuousAt_const.mul (continuousAt_fst.div continuousAt_snd.fst hκ.ne')
  have hp : ContinuousAt (fun z : ℝ×(ℝ×ℝ) => (N:ℝ)*z.1) (0,(κ,s)) :=
    continuousAt_const.mul continuousAt_fst
  filter_upwards [hcoords,
    continuousAt_fst.eventually (Iio_mem_nhds hδ),
    (continuousAt_snd.fst.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (show |κ-κ| < b by simpa)),
    (continuousAt_snd.snd.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (show |s-s| < δ by simpa)),
    continuousAt_snd.fst.eventually (Ioi_mem_nhds hκ),
    hq.eventually (Iio_mem_nhds (show (N:ℝ)*(0/κ) < 1 by simp)),
    hp.eventually (Iio_mem_nhds (show (N:ℝ)*0 < 1 by simp))]
      with z hz hδz hbz hsz hκz hNzU hNzV
  intro hρ n hn v
  have hreg := hz hρ
  have hId := hgerm z hρ hδz hbz hsz
  have hnU : (n:ℝ)*(z.1/z.2.1) < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (div_pos hρ hκz).le).trans_lt hNzU
  have hnV : (n:ℝ)*z.1 < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hρ.le).trans_lt hNzV
  have hU := ((family s).complexPotentialDataU hs).reciprocalSource_composed_directionalJet_continuousOn
    n (hreg.1.1.of_le (by exact_mod_cast hn)) (div_pos hρ hκz) hnU v
  have hV := ((family s).complexPotentialDataV hs).reciprocalSource_composed_directionalJet_continuousOn
    n (hreg.2.1.of_le (by exact_mod_cast hn)) hρ hnV v
  constructor
  · apply hU.congr
    intro r hr
    have he := ((hId.2.2 r hr).1.iteratedFDeriv ℝ n).eq_of_nhds
    exact congrArg (fun A => A v) he
  · apply hV.congr
    intro r hr
    have he := ((hId.2.2 r hr).2.iteratedFDeriv ℝ n).eq_of_nhds
    exact congrArg (fun A => A v) he

theorem ExpansionParameterInterval.uniform_source_parameter_directional_continuity
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ, ∀ n ≤ N, ∀ v : Fin n → ℝ×(ℝ×ℝ),
      ContinuousOn (fun r => iteratedFDeriv ℝ n
        (fun y => finiteSourceMapU y r) (ρ,(κ,s)) v) (Ici 0) ∧
      ContinuousOn (fun r => iteratedFDeriv ℝ n
        (fun y => finiteSourceMapV y r) (ρ,(κ,s)) v) (Ici 0) := by
  let Q : ℝ → (ℝ×ℝ) → ℝ → Prop := fun _ p ρ =>
    ∀ n ≤ N, ∀ v : Fin n → ℝ×(ℝ×ℝ),
      ContinuousOn (fun r => iteratedFDeriv ℝ n (fun y => finiteSourceMapU y r) (ρ,p) v) (Ici 0) ∧
      ContinuousOn (fun r => iteratedFDeriv ℝ n (fun y => finiteSourceMapV y r) (ρ,p) v) (Ici 0)
  obtain ⟨δ,C,hδ,_hC,hh⟩ := compact_uniform_positive_property
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc k₀ k₁ ×ˢ Icc l u)) Q
    (fun _ _ _ h => h) (by
      intro p hp
      have he := finiteSourceMap_eventually_directional_continuity globalSolution
        (hJ.finite hp.2) (hk₀.trans_le hp.1.1) N
      obtain ⟨a,ha,he⟩ := Metric.eventually_nhds_iff.mp he
      refine ⟨a/2,1,half_pos ha,by norm_num,?_⟩
      filter_upwards [Metric.ball_mem_nhds p (half_pos ha)] with q hq
      intro ρ hρ
      apply he ?_ hρ.1
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hρ.1]
      exact max_lt (hρ.2.trans_lt (by linarith)) ((Metric.mem_ball.mp hq).trans (by linarith)))
  exact ⟨δ,hδ,fun κ hκ s hs ρ hρ => hh (κ,s) ⟨hκ,hs⟩ ρ hρ⟩

end RadialPower

#print axioms RadialPower.finiteSourceMap_eventually_directional_continuity
#print axioms RadialPower.ExpansionParameterInterval.uniform_source_parameter_directional_continuity
