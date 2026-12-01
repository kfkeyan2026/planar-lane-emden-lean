import FiniteTailSourceIdentification
import FiniteTailAbsoluteCoordinates
import FiniteTailCompactProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.ProjectedLinear

theorem profileExtend_joint_continuous :
    Continuous (fun z : LogProfileSpace × ℝ => profileExtend z.1 z.2) := by
  exact continuous_fst.eval ((continuous_snd.max continuous_const).subtype_mk _)

theorem powerArgument_joint_continuous (d : ComplexPotentialData) :
    Continuous (fun z : LogProfileSpace × ℝ => d.powerArgument z.1 (max z.2 0)) := by
  have hr : Continuous (fun z : LogProfileSpace × ℝ => max z.2 0) :=
    continuous_snd.max continuous_const
  have hm : MapsTo (fun z : LogProfileSpace × ℝ => max z.2 0) univ (Ici 0) :=
    fun z _ => show 0 ≤ max z.2 0 from le_max_right _ _
  have hB := d.base_continuous.comp hr.continuousOn hm
  have hW := (globalLogWeight_continuousOn d.B_continuous).comp hr.continuousOn hm
  have he := Complex.continuous_re.comp
    (profileExtend_joint_continuous.comp (continuous_fst.prodMk hr))
  exact continuousOn_univ.mp (hB.add (hW.mul he.continuousOn))

/-- A genuine joint parameter/radius statement follows from the uniform
identity with the constructed Banach branch. The same germ works for all
radii; separate continuity is not being substituted for joint continuity. -/
theorem finiteProfile_eventually_joint_continuous
    (family : ∀ s, RadialShooting.Solution s) {s κ : ℝ}
    (hs : s ∈ finiteMassParameters family) (hκ : 0 < κ) :
    ∀ᶠ z : ℝ×(ℝ×ℝ) in 𝓝 (0,(κ,s)), 0 < z.1 →
      1 < 1/z.1 ∧ 1 < z.2.1/z.1 ∧ ∀ r : ℝ,
      ContinuousAt (fun w : (ℝ×(ℝ×ℝ))×ℝ =>
        finiteProfileMap w.1.1 w.1.2.1 w.1.2.2 (max w.2 0)) (z,r) := by
  obtain ⟨D,B,hD,hB,_hBκ,hmatch⟩ :=
    reciprocal_arguments_match_power_family_uniform family hs hκ
  obtain ⟨C,hC,hcoords⟩ :=
    (family s).absolute_reciprocal_coordinates_uniform_jets hs hκ 0
  let δ := min D (min (1/2) (κ/4))
  let b := min B (κ/2)
  have hδ : 0 < δ := lt_min hD (lt_min (by norm_num) (by positivity))
  have hb : 0 < b := lt_min hB (half_pos hκ)
  have hpq (y : ℝ×(ℝ×ℝ)) (hy : 0 < y.1) (hyδ : y.1 < δ)
      (hyb : |y.2.1-κ| < b) : 1 < 1/y.1 ∧ 1 < y.2.1/y.1 := by
    have hρ1 : y.1 < 1/2 := (hyδ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hρκ : y.1 < κ/4 := (hyδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hκlower : κ/2 < y.2.1 := by
      have hh := (abs_lt.mp (hyb.trans_le (min_le_right _ _))).1
      linarith
    exact ⟨(lt_div_iff₀ hy).mpr (by linarith), (lt_div_iff₀ hy).mpr (by linarith)⟩
  filter_upwards [hcoords,continuousAt_fst.eventually (Iio_mem_nhds hδ),
    (continuousAt_snd.fst.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (show |κ-κ| < b by simpa)),
    (continuousAt_snd.snd.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (show |s-s| < δ by simpa))] with z hz hzδ hzb hzs
  intro hz0
  refine ⟨(hpq z hz0 hzδ hzb).1,(hpq z hz0 hzδ hzb).2,?_⟩
  intro r
  have hcu : ContinuousAt (fun w : (ℝ×(ℝ×ℝ))×ℝ =>
      ((family s).absoluteReciprocalCoordinateU hs w.1).2) (z,r) :=
    ContinuousAt.comp (f := fun w : (ℝ×(ℝ×ℝ))×ℝ => w.1) (x := (z,r))
      ((hz hz0).1.1.continuousAt.snd) continuousAt_fst
  have hcv : ContinuousAt (fun w : (ℝ×(ℝ×ℝ))×ℝ =>
      ((family s).absoluteReciprocalCoordinateV hs w.1).2) (z,r) :=
    ContinuousAt.comp (f := fun w : (ℝ×(ℝ×ℝ))×ℝ => w.1) (x := (z,r))
      ((hz hz0).2.1.continuousAt.snd) continuousAt_fst
  have hU := (powerArgument_joint_continuous ((family s).complexPotentialDataU hs)).continuousAt.comp
    (hcu.prodMk continuousAt_snd)
  have hV := (powerArgument_joint_continuous ((family s).complexPotentialDataV hs)).continuousAt.comp
    (hcv.prodMk continuousAt_snd)
  apply (hU.prodMk hV).congr_of_eventuallyEq
  have he : ∀ᶠ y : (ℝ×(ℝ×ℝ))×ℝ in 𝓝 (z,r),
      0 < y.1.1 ∧ y.1.1 < δ ∧ |y.1.2.1-κ| < b ∧ |y.1.2.2-s| < δ := by
    filter_upwards [continuousAt_fst.fst.eventually (Ioi_mem_nhds hz0),
      continuousAt_fst.fst.eventually (Iio_mem_nhds hzδ),
      (continuousAt_fst.snd.fst.sub continuousAt_const).abs.eventually (Iio_mem_nhds hzb),
      (continuousAt_fst.snd.snd.sub continuousAt_const).abs.eventually (Iio_mem_nhds hzs)]
      with y hy₀ hyδ hyb hys
    exact ⟨hy₀,hyδ,hyb,hys⟩
  filter_upwards [he] with y hy
  have hyq := hpq y.1 hy.1 hy.2.1 hy.2.2.1
  let a := globalPowerSolution (1/y.1.1) (y.1.2.1/y.1.1) (s+(y.1.2.2-s)) hyq.1 hyq.2
  have ha := hmatch y.1.2.1 (hy.2.2.1.le.trans (min_le_left _ _)) y.1.1 (y.1.2.2-s)
    hy.1 (hy.2.1.le.trans (min_le_left _ _))
    (hy.2.2.2.le.trans (min_le_left _ _)) a (max y.2 0) (le_max_right _ _)
  have heq : finiteProfileMap y.1.1 y.1.2.1 y.1.2.2 (max y.2 0)=
      (a.u (max y.2 0),a.v (max y.2 0)) := by
    have hσ : s+(y.1.2.2-s)=y.1.2.2 := by ring
    let T := fun σ => ((globalPowerSolution (1/y.1.1) (y.1.2.1/y.1.1) σ hyq.1 hyq.2).u (max y.2 0),
      (globalPowerSolution (1/y.1.1) (y.1.2.1/y.1.1) σ hyq.1 hyq.2).v (max y.2 0))
    exact (finiteProfileMap_eq _ _ _ _ hyq.1 hyq.2).trans (congrArg T hσ.symm)
  exact heq.trans (Prod.ext ha.1.symm ha.2.symm)

theorem _root_.RadialPower.ExpansionParameterInterval.uniform_profile_joint_continuity
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ, 1 < 1/ρ ∧ 1 < κ/ρ ∧ ∀ r : ℝ,
      ContinuousAt (fun w : (ℝ×(ℝ×ℝ))×ℝ =>
        finiteProfileMap w.1.1 w.1.2.1 w.1.2.2 (max w.2 0)) ((ρ,(κ,s)),r) := by
  let Q : ℝ → (ℝ×ℝ) → ℝ → Prop := fun _ p ρ =>
    1 < 1/ρ ∧ 1 < p.1/ρ ∧ ∀ r : ℝ,
      ContinuousAt (fun w : (ℝ×(ℝ×ℝ))×ℝ =>
        finiteProfileMap w.1.1 w.1.2.1 w.1.2.2 (max w.2 0)) ((ρ,p),r)
  obtain ⟨δ,C,hδ,_hC,hh⟩ := compact_uniform_positive_property
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc k₀ k₁ ×ˢ Icc l u)) Q
    (fun _ _ _ h => h) (by
      intro p hp
      have he := finiteProfile_eventually_joint_continuous globalSolution
        (hJ.finite hp.2) (hk₀.trans_le hp.1.1)
      obtain ⟨a,ha,he⟩ := Metric.eventually_nhds_iff.mp he
      refine ⟨a/2,1,half_pos ha,by norm_num,?_⟩
      filter_upwards [Metric.ball_mem_nhds p (half_pos ha)] with q hq
      intro ρ hρ
      dsimp only [Q]
      apply he (y := (ρ,q)) ?_ hρ.1
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hρ.1]
      exact max_lt (hρ.2.trans_lt (by linarith)) ((Metric.mem_ball.mp hq).trans (by linarith)))
  exact ⟨δ,hδ,fun κ hκ s hs ρ hρ => hh (κ,s) ⟨hκ,hs⟩ ρ hρ⟩

end RadialPower.ProjectedLinear
