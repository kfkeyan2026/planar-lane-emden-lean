import LinearFiniteProfileContinuity
import ResidualPotentialContinuous
import FiniteExpansionComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.ProjectedLinear
open Geometric ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem amplitude_pair_continuousAt {T : Type*} [TopologicalSpace T]
    {p q L : T → ℝ} {t : T} (hp : ContinuousAt p t) (hq : ContinuousAt q t)
    (hL : ContinuousAt L t) (hpt : 1 < p t) (hqt : 1 < q t) :
    ContinuousAt (fun z => amplitudeU (p z) (q z) (L z)) t ∧
    ContinuousAt (fun z => amplitudeV (p z) (q z) (L z)) t := by
  have hp0 : 0 < p t := zero_lt_one.trans hpt
  have hq0 : 0 < q t := zero_lt_one.trans hqt
  have hd : p t*q t-1 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hpt) (sub_pos.mpr hqt)]
  have hlp := hp.log hp0.ne'
  have hlq := hq.log hq0.ne'
  constructor
  · unfold amplitudeU
    apply Real.continuous_exp.continuousAt.comp
    exact (((((continuousAt_const.mul (hp.add continuousAt_const)).mul hL).sub
      (hp.mul hlp)).sub hlq).div ((hp.mul hq).sub continuousAt_const) hd)
  · unfold amplitudeV
    apply Real.continuous_exp.continuousAt.comp
    exact (((((continuousAt_const.mul (hq.add continuousAt_const)).mul hL).sub
      (hq.mul hlq)).sub hlp).div ((hp.mul hq).sub continuousAt_const) hd)

theorem matchedProfile_eq_finiteProfile {p κ t r : ℝ} (hp : 1 < p) (hq : 1 < κ*p) :
    ((matchedProfile p κ t hp hq).u r,(matchedProfile p κ t hp hq).v r)=
      finiteProfileMap (1/p) κ (massRatioParameter globalSolution κ+t/p) r := by
  exact (finiteProfileMap_original_exponents p κ
    (massRatioParameter globalSolution κ+t/p) r hp hq).symm

/-- Actual cell values, including at their moving centers, are jointly
continuous. The cutoff precedes every parameterized family and all radii. -/
theorem _root_.RadialPower.ExpansionParameterInterval.uniform_matched_cells_continuous
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 0 < P ∧ ∀ (T : Type*) [TopologicalSpace T] (n : ℕ)
      (p κ : T → ℝ) (ξ : T → Fin n → Plane) (z : T → Fin n → ℝ×ℝ),
      Continuous p → Continuous κ → Continuous ξ → Continuous z →
      (∀ t, P ≤ p t) → (∀ t, κ t ∈ Icc k₀ k₁) →
      (∀ t j, massRatioParameter globalSolution (κ t)+(z t j).2/p t ∈ Icc l u) →
      ∀ (hp : ∀ t, 1 < p t) (hq : ∀ t, 1 < κ t*p t), ∀ j,
      Continuous (fun w : T×Plane => matchedCellU (p w.1) (κ w.1) (hp w.1) (hq w.1)
        (ξ w.1) (z w.1) j w.2) ∧
      Continuous (fun w : T×Plane => matchedCellV (p w.1) (κ w.1) (hp w.1) (hq w.1)
        (ξ w.1) (z w.1) j w.2) := by
  obtain ⟨δ,hδ,hprof⟩ := hJ.uniform_profile_joint_continuity hk₀
  refine ⟨max 2 (1/δ),lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro T _ n p κ ξ z hpc hκc hξc hzc hP hκI hs hp hq j
  have hκpos (t:T) : 0 < κ t := hk₀.trans_le (hκI t).1
  have hp0 (t:T) : 0 < p t := zero_lt_one.trans (hp t)
  have hρ (t:T) : 1/p t ∈ Ioc 0 δ := by
    refine ⟨one_div_pos.mpr (hp0 t),?_⟩
    have hh : 1/δ ≤ p t := (le_max_right _ _).trans (hP t)
    exact (one_div_le (hp0 t) hδ).mpr hh
  have hsc : Continuous (fun t => massRatioParameter globalSolution (κ t)+(z t j).2/p t) := by
    have hm : Continuous (fun t => massRatioParameter globalSolution (κ t)) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (massRatioParameter_continuousAt globalSolution (hκpos t)).comp hκc.continuousAt)
    exact hm.add (((continuous_apply j).comp hzc).snd.div hpc (fun t=>(hp0 t).ne'))
  have hrate : Continuous (fun t => concentrationRate (κ t)) :=
    hκc.div (continuous_const.mul (continuous_const.add hκc)) (fun t=>by
      have := hκpos t
      positivity)
  have hLc : Continuous (fun t => p t*concentrationRate (κ t)+(z t j).1) :=
    (hpc.mul hrate).add (((continuous_apply j).comp hzc).fst)
  let L := fun t => p t*concentrationRate (κ t)+(z t j).1
  let r := fun w:T×Plane => (Real.exp (-L w.1))⁻¹*‖w.2-ξ w.1 j‖
  have hrc : Continuous r := ((Real.continuous_exp.comp (hLc.neg.comp continuous_fst)).inv₀
    (fun _=>Real.exp_ne_zero _)).mul
      (continuous_snd.sub (((continuous_apply j).comp hξc).comp continuous_fst)).norm
  have hr0 (w:T×Plane) : 0 ≤ r w := by dsimp [r]; positivity
  have hargs : Continuous (fun w:T×Plane =>
      ((1/p w.1,(κ w.1,massRatioParameter globalSolution (κ w.1)+(z w.1 j).2/p w.1)),r w)) :=
    (((continuous_const.div hpc (fun t=>(hp0 t).ne')).prodMk
      (hκc.prodMk hsc)).comp continuous_fst).prodMk hrc
  have hprofile : Continuous (fun w:T×Plane =>
      ((matchedProfile (p w.1) (κ w.1) (z w.1 j).2 (hp w.1) (hq w.1)).u (r w),
       (matchedProfile (p w.1) (κ w.1) (z w.1 j).2 (hp w.1) (hq w.1)).v (r w))) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    have hh : ContinuousAt (fun w:T×Plane => finiteProfileMap (1/p w.1) (κ w.1)
        (massRatioParameter globalSolution (κ w.1)+(z w.1 j).2/p w.1) (max (r w) 0)) w :=
      ContinuousAt.comp (f := fun w:T×Plane =>
        ((1/p w.1,(κ w.1,massRatioParameter globalSolution (κ w.1)+(z w.1 j).2/p w.1)),r w))
        (x := w) ((hprof (κ w.1) (hκI w.1)
          (massRatioParameter globalSolution (κ w.1)+(z w.1 j).2/p w.1) (hs w.1 j)
          (1/p w.1) (hρ w.1)).2.2 (r w)) hargs.continuousAt
    simpa only [max_eq_left (hr0 _),←matchedProfile_eq_finiteProfile (hp _) (hq _)] using hh
  have hamp : Continuous (fun t=>amplitudeU (p t) (κ t*p t) (L t)) ∧
      Continuous (fun t=>amplitudeV (p t) (κ t*p t) (L t)) :=
    ⟨continuous_iff_continuousAt.mpr (fun t=>(amplitude_pair_continuousAt
      hpc.continuousAt (hκc.mul hpc).continuousAt hLc.continuousAt (hp t) (hq t)).1),
     continuous_iff_continuousAt.mpr (fun t=>(amplitude_pair_continuousAt
      hpc.continuousAt (hκc.mul hpc).continuousAt hLc.continuousAt (hp t) (hq t)).2)⟩
  exact ⟨((hamp.1.div (hκc.mul hpc) (fun t=>(zero_lt_one.trans (hq t)).ne')).comp
    continuous_fst).mul (((hκc.mul hpc).comp continuous_fst).add hprofile.fst),
    ((hamp.2.div hpc (fun t=>(hp0 t).ne')).comp continuous_fst).mul
      ((hpc.comp continuous_fst).add hprofile.snd)⟩

end RadialPower.ProjectedLinear
