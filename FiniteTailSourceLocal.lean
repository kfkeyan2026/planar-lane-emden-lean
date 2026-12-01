import FiniteTailSourceChain
import FiniteTailSourceIdentification
import FiniteTailAbsoluteCoordinates
import FiniteTailMixedSourceJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem finiteSourceMap_local_jet_bound
    (family : ∀ s, RadialShooting.Solution s) (N : ℕ)
    {l u m s κ₀ : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 2 < m) (hA : m < shootingMassA family u) (hB : m < shootingMassB family l)
    (hs : s ∈ finiteMassParameters family) (hκ₀ : 0 < κ₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ p : ℝ×ℝ in 𝓝 (κ₀,s),
      ∀ ρ ∈ Ioc 0 δ, p.2 ∈ Icc l u →
      1 < 1/ρ ∧ 1 < p.1/ρ ∧ ∀ r ≥ 1,
      ContDiffAt ℝ N (fun z => finiteSourceMapU z r) (ρ,p) ∧
      ContDiffAt ℝ N (fun z => finiteSourceMapV z r) (ρ,p) ∧
      ‖iteratedFDeriv ℝ N (fun z => finiteSourceMapU z r) (ρ,p)‖+
        ‖iteratedFDeriv ℝ N (fun z => finiteSourceMapV z r) (ρ,p)‖ ≤ C*r^(-m) := by
  obtain ⟨D,b,hD,hb,hgerm⟩ := finiteSourceMap_matches_reciprocal_germ family hs hκ₀
  obtain ⟨D₁,b₁,hD₁,hb₁,_hbκ,hargs⟩ := reciprocal_arguments_match_power_family_uniform family hs hκ₀
  obtain ⟨B,hB1,hcoords⟩ := (family s).absolute_reciprocal_coordinates_uniform_jets hs hκ₀ N
  obtain ⟨a,ha,hcoords⟩ := Metric.eventually_nhds_iff.mp hcoords
  obtain ⟨M,hM,hweight⟩ := (family s).global_weight_log_constant hs
  obtain ⟨d,E,hd,hE,hN,houter⟩ := finite_power_uniform_mixed_source_jets family N N hl hu hm hA hB
  let δ := min (a/2) (min (D/2) (min D₁ (min d ((κ₀/2)*d))))
  have hδ : 0 < δ := lt_min (half_pos ha) (lt_min (half_pos hD)
    (lt_min hD₁ (lt_min hd (mul_pos (half_pos hκ₀) hd))))
  let C := 2*(N.factorial:ℝ)*E*(M*B)^N
  have hC : 0 < C := by
    have hBpos : 0 < B := zero_lt_one.trans_le hB1
    have hMpos : 0 < M := zero_lt_one.trans_le hM
    have hfac : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    dsimp [C]
    positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  filter_upwards [Metric.ball_mem_nhds (κ₀,s) (half_pos ha),
    (continuousAt_fst.sub continuousAt_const).abs.eventually (Iio_mem_nhds (show |κ₀-κ₀| < b by simpa)),
    (continuousAt_fst.sub continuousAt_const).abs.eventually (Iio_mem_nhds (show |κ₀-κ₀| < b₁ by simpa)),
    (continuousAt_fst.sub continuousAt_const).abs.eventually (Iio_mem_nhds (show |κ₀-κ₀| < κ₀/2 by simpa using half_pos hκ₀)),
    (continuousAt_snd.sub continuousAt_const).abs.eventually (Iio_mem_nhds (show |s-s| < D by simpa)),
    (continuousAt_snd.sub continuousAt_const).abs.eventually (Iio_mem_nhds (show |s-s| < D₁ by simpa))]
      with p hpa hpb hpb₁ hpκ hps hps₁
  dsimp only [Pi.sub_apply] at hpb hpb₁ hpκ hps hps₁
  intro ρ hρ hpJ
  have hρa : ρ ≤ a/2 := hρ.2.trans (min_le_left _ _)
  have hρD : ρ < D := (hρ.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hρD₁ : ρ ≤ D₁ := hρ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρd : ρ ≤ d := hρ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hρκd : ρ ≤ (κ₀/2)*d := hρ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hpkl : κ₀/2 < p.1 := by have hh := (abs_lt.mp hpκ).1; linarith
  have hpk : 0 < p.1 := (half_pos hκ₀).trans hpkl
  have hρqd : ρ/p.1 ≤ d := (div_le_iff₀ hpk).mpr
    (hρκd.trans (by nlinarith [mul_le_mul_of_nonneg_right hpkl.le hd.le]))
  have hzdist : dist (ρ,p) (0,(κ₀,s)) < a := by
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hρ.1]
    exact max_lt (by linarith) ((Metric.mem_ball.mp hpa).trans (by linarith))
  have hc := hcoords hzdist hρ.1
  have hg := hgerm (ρ,p) hρ.1 hρD hpb hps
  refine ⟨hg.1,hg.2.1,?_⟩
  intro r hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  let q := globalPowerSolution (1/ρ) (p.1/ρ) (s+(p.2-s)) hg.1 hg.2.1
  have harg := hargs p.1 hpb₁.le ρ (p.2-s) hρ.1 hρD₁ hps₁.le q r hr0
  have hpJ' : s+(p.2-s) ∈ Icc l u := by
    convert! hpJ using 1
    ring
  have ho := houter (1/ρ) (p.1/ρ) (s+(p.2-s)) (one_div_pos.mpr hρ.1)
    (div_pos hpk hρ.1) (by simpa using hρd) (by simpa only [one_div_div] using hρqd)
    hpJ' q
  have hNr : (N:ℝ)*ρ < 1 := (mul_le_mul_of_nonneg_left hρd (Nat.cast_nonneg N)).trans_lt hN
  have hNq : (N:ℝ)*(ρ/p.1) < 1 := (mul_le_mul_of_nonneg_left hρqd (Nat.cast_nonneg N)).trans_lt hN
  have hCU := ((family s).complexPotentialDataU hs).reciprocalSource_comp_jet_bound N
    hc.1.1 hB1 hM (fun i _ hi => hc.1.2 i hi) hr0 (hweight r hr0)
    (show 0 < (((family s).absoluteReciprocalCoordinateU hs (ρ,p)).1) from div_pos hρ.1 hpk)
    hNq (A := E*r^(-m)) (fun i hi => ?_)
  · have hCV := ((family s).complexPotentialDataV hs).reciprocalSource_comp_jet_bound N
      hc.2.1 hB1 hM (fun i _ hi => hc.2.2 i hi) hr0 (hweight r hr0)
      hρ.1 hNr (A := E*r^(-m)) (fun i hi => ?_)
    · have heU : (fun z => finiteSourceMapU z r) =ᶠ[𝓝 (ρ,p)]
          (fun z => ((family s).complexPotentialDataU hs).reciprocalSource
            ((family s).absoluteReciprocalCoordinateU hs z) r) := (hg.2.2 r hr0).1
      have heV : (fun z => finiteSourceMapV z r) =ᶠ[𝓝 (ρ,p)]
          (fun z => ((family s).complexPotentialDataV hs).reciprocalSource
            ((family s).absoluteReciprocalCoordinateV hs z) r) := (hg.2.2 r hr0).2
      refine ⟨hCU.1.congr_of_eventuallyEq heU,hCV.1.congr_of_eventuallyEq heV,?_⟩
      rw [(heU.iteratedFDeriv ℝ N).eq_of_nhds,(heV.iteratedFDeriv ℝ N).eq_of_nhds]
      dsimp [C]
      nlinarith only [hCU.2,hCV.2]
    · have hh := ho i hi r hr
      change ‖iteratedFDerivWithin ℝ i (fun z : ℝ×ℝ => parameterPower z.1 z.2)
        {z | 0 ≤ z.1} (ρ,((family s).complexPotentialDataV hs).powerArgument
          (((family s).reciprocalCoordinateV hs (ρ,(p.1,p.2-s))).2) r)‖*
          radialLogWeight r^N ≤ E*r^(-m)
      rw [harg.2]
      simpa only [one_div_one_div,one_div_div,div_one] using
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _))
          (pow_nonneg (radialLogWeight_pos hr0).le N)).trans hh
  · have hh := ho i hi r hr
    change ‖iteratedFDerivWithin ℝ i (fun z : ℝ×ℝ => parameterPower z.1 z.2)
      {z | 0 ≤ z.1} (ρ/p.1,((family s).complexPotentialDataU hs).powerArgument
        (((family s).reciprocalCoordinateU hs (ρ,(p.1,p.2-s))).2) r)‖*
        radialLogWeight r^N ≤ E*r^(-m)
    rw [harg.1]
    simpa only [one_div_one_div,one_div_div,div_one] using
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _))
        (pow_nonneg (radialLogWeight_pos hr0).le N)).trans hh

end RadialPower

#print axioms RadialPower.finiteSourceMap_local_jet_bound
