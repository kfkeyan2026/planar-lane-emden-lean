import FiniteExpansionActualCoefficientExpansion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Fixed-order regularity of the literal finite moment map, in all three
physical parameters, on one common local positive-rho range. -/
theorem finiteMomentMap_joint_contDiffAt_local
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℝ×ℝ in 𝓝 (κ₀,s), ∀ ρ ∈ Ioc 0 ε,
      ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => finiteMomentMap z.1.1 z.1.2 z.2) ((ρ,p.1),p.2) := by
  obtain ⟨δ,b,hδ,hb,hmatch⟩ := finiteMomentMap_matches_ratio_uniform family hs hκ₀
  obtain ⟨a,C,ha,_hC,hreg⟩ := local_finite_jet_uniform_bound
    ((family s).centeredRatioMoments_contDiffAt hs hκ₀ N)
  have hlocal : ∀ᶠ p : ℝ×ℝ in 𝓝 0, ∀ ρ ∈ Ioc 0 (min (δ/2) (a^2)),
      ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => finiteMomentMap z.1.1 z.1.2 z.2)
        ((ρ,κ₀+p.1),s+p.2) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ×ℝ) (lt_min hb (lt_min ha hδ))] with p hp
    rw [Metric.mem_ball,dist_zero_right] at hp
    have hpb : |p.1| < b := (norm_fst_le p).trans_lt (hp.trans_le (min_le_left _ _))
    have hpa : ‖p‖ ≤ a := (hp.le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hpd : |p.2| < δ := (norm_snd_le p).trans_lt
      ((hp.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
    intro ρ hρ
    have hρδ : ρ < δ := lt_of_le_of_lt (hρ.2.trans (min_le_left _ _)) (by linarith)
    have hpoint : ‖((Real.sqrt ρ,p.1),p.2)‖ ≤ a := by
      rw [Prod.norm_def,Prod.norm_def]
      refine max_le (max_le ?_ ((norm_fst_le p).trans hpa)) ((norm_snd_le p).trans hpa)
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_iff).mpr ⟨ha.le,hρ.2.trans (min_le_right _ _)⟩
    let γ : (ℝ×ℝ)×ℝ → (ℝ×ℝ)×ℝ :=
      fun z => ((Real.sqrt z.1.1,z.1.2-κ₀),z.2-s)
    have hγ : ContDiffAt ℝ N γ ((ρ,κ₀+p.1),s+p.2) :=
      ((contDiffAt_fst.fst.sqrt hρ.1.ne').prodMk
        (contDiffAt_fst.snd.sub contDiffAt_const)).prodMk
          (contDiffAt_snd.sub contDiffAt_const)
    have hγpoint : γ ((ρ,κ₀+p.1),s+p.2)=((Real.sqrt ρ,p.1),p.2) := by simp [γ]
    have hc := (hreg _ hpoint).1
    rw [←hγpoint] at hc
    have hcomp := hc.comp _ hγ
    have heq : (fun z => (family s).centeredRatioMoments hs κ₀ (γ z)) =ᶠ[𝓝 ((ρ,κ₀+p.1),s+p.2)]
        (fun z => finiteMomentMap z.1.1 z.1.2 z.2) := by
      have hκb : |(κ₀+p.1)-κ₀| < b := by simpa using hpb
      have hσd : |(s+p.2)-s| < δ := by simpa using hpd
      filter_upwards [
        (continuousAt_fst.fst : ContinuousAt (fun z : (ℝ×ℝ)×ℝ => z.1.1) _).eventually (Ioi_mem_nhds hρ.1),
        (continuousAt_fst.fst : ContinuousAt (fun z : (ℝ×ℝ)×ℝ => z.1.1) _).eventually (Iio_mem_nhds hρδ),
        ((continuousAt_fst.snd.sub continuousAt_const).abs : ContinuousAt
          (fun z : (ℝ×ℝ)×ℝ => |z.1.2-κ₀|) _).eventually (Iio_mem_nhds hκb),
        ((continuousAt_snd.sub continuousAt_const).abs : ContinuousAt
          (fun z : (ℝ×ℝ)×ℝ => |z.2-s|) _).eventually (Iio_mem_nhds hσd)] with z hz0 hzd hzk hzs
      simpa only [Solution.centeredRatioMoments,γ,add_sub_cancel] using
        (hmatch z.1.2 hzk.le z.1.1 (z.2-s) hz0 hzd.le hzs.le).2.2
    exact hcomp.congr_of_eventuallyEq heq.symm
  refine ⟨min (δ/2) (a^2),lt_min (half_pos hδ) (sq_pos_of_pos ha),?_⟩
  have ht : Tendsto (fun p : ℝ×ℝ => (p.1-κ₀,p.2-s)) (𝓝 (κ₀,s)) (𝓝 0) := by
    convert! (((continuousAt_fst.sub continuousAt_const).prodMk
      (continuousAt_snd.sub continuousAt_const) :
      ContinuousAt (fun p : ℝ×ℝ => (p.1-κ₀,p.2-s)) (κ₀,s)).tendsto) using 1
    simp [Prod.zero_eq_mk]
  filter_upwards [ht.eventually hlocal] with p hp
  simpa only [add_sub_cancel] using hp

theorem ExpansionParameterInterval.uniform_coefficient_fixed_order_smooth
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u, ∀ ρ ∈ Ioc 0 δ,
      ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => finiteCoefficientMap z.1.1 z.1.2 z.2) ((ρ,κ),s) := by
  obtain ⟨δ,_C,hδ,_hC,hbound⟩ := compact_uniform_positive_quadratic_bound
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc k₀ k₁ ×ˢ Icc l u))
    (fun p ρ => ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => finiteMomentMap z.1.1 z.1.2 z.2)
      ((ρ,p.1),p.2)) (fun _ _ => (0:ℝ)) (by
      intro p hp
      obtain ⟨ε,hε,hh⟩ := finiteMomentMap_joint_contDiffAt_local globalSolution
        (hJ.finite hp.2) (hk₀.trans_le hp.1.1) N
      refine ⟨ε,1,hε,by norm_num,?_⟩
      filter_upwards [hh] with x hx
      intro ρ hρ
      exact ⟨hx ρ hρ,by positivity⟩)
  refine ⟨δ,hδ,?_⟩
  intro κ hκ s hs ρ hρ
  have hc := (hbound (κ,s) ⟨hκ,hs⟩ ρ hρ).1
  exact hc.add (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

theorem ExpansionParameterInterval.uniform_coefficient_fixed_order_smooth_p
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (N : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < κ*p ∧
      ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => finiteCoefficientMap (1/z.1.1) z.1.2 z.2)
        ((p,κ),s) := by
  obtain ⟨δ,hδ,hsmooth⟩ := hJ.uniform_coefficient_fixed_order_smooth hk₀ N
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨P,hP,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hρδ,_hρq,_hstart⟩ := hcut p κ s hp hκ.1 hs.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hc := hsmooth κ hκ s hs (1/p) ⟨one_div_pos.mpr hp0,hρδ⟩
  refine ⟨hp1,hq1,?_⟩
  exact hc.comp (f := fun z : (ℝ×ℝ)×ℝ => ((1/z.1.1,z.1.2),z.2)) ((p,κ),s)
    (((contDiffAt_const.div contDiffAt_fst.fst hp0.ne').prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd)

theorem entireCoefficientMap_contDiffAt (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) (N : ℕ) :
    ContDiffAt ℝ N (entireCoefficientMap family) s := by
  have hc := entireMomentFamily_contDiffAt family hs (κ := 1) (by norm_num) N
  exact hc.add (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

end RadialPower

#print axioms RadialPower.finiteMomentMap_joint_contDiffAt_local
#print axioms RadialPower.ExpansionParameterInterval.uniform_coefficient_fixed_order_smooth
#print axioms RadialPower.ExpansionParameterInterval.uniform_coefficient_fixed_order_smooth_p
#print axioms RadialPower.entireCoefficientMap_contDiffAt
