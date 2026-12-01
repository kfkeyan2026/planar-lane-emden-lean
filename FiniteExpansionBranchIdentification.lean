import FiniteExpansionSquaredBranch
import FiniteExpansionFiniteResidual
import FiniteExpansionPointwiseLogLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- The genuine IFT branch equals every actual finite-power solution on
a uniform neighbourhood of reciprocal exponents zero and a finite-mass
central value, simultaneously for the whole radial half-line. -/
theorem squaredBranch_matches_power_family (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q σ : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → |σ-s| ≤ δ →
      ∀ a : PowerSolution p q σ, ∀ r : Ici (0:ℝ),
      ((family s).squaredBranch hs ((Real.sqrt (1/p),Real.sqrt (1/q)),σ-s)).1 r=
        (((a.u r-(family s).u r:ℝ):ℂ)/(globalLogWeight (family s).sourceMajorant r:ℂ)) ∧
      ((family s).squaredBranch hs ((Real.sqrt (1/p),Real.sqrt (1/q)),σ-s)).2 r=
        (((a.v r-(family s).v r:ℝ):ℂ)/(globalLogWeight (family s).sourceMajorant r:ℂ)) := by
  obtain ⟨l,u,hl,hu,hlJ,huJ⟩ := finite_mass_neighbors family hs
  let m := (2+min (shootingMassA family u) (shootingMassB family l))/2
  have hm : 2 < m := by
    have hmin : 2 < min (shootingMassA family u) (shootingMassB family l) :=
      lt_min (shooting_masses_identity family huJ).1 (shooting_masses_identity family hlJ).2.1
    dsimp [m]
    linarith
  have hA : m < shootingMassA family u := by
    have hh := min_le_left (shootingMassA family u) (shootingMassB family l)
    dsimp [m] at *
    linarith
  have hB : m < shootingMassB family l := by
    have hh := min_le_right (shootingMassA family u) (shootingMassB family l)
    dsimp [m] at *
    linarith
  obtain ⟨C,hC,hvary⟩ := parameter_profiles_uniform_log_lipschitz family hlJ huJ
  obtain ⟨ε,hε,hunique⟩ := Metric.mem_nhds_iff.mp ((family s).squaredBranch_local_unique hs)
  let η := min ε (min ((family s).complexPotentialDataU hs).radius
    ((family s).complexPotentialDataV hs).radius)
  have hη : 0 < η := lt_min hε (lt_min
    ((family s).complexPotentialDataU hs).radius_pos
    ((family s).complexPotentialDataV hs).radius_pos)
  have hηε : η ≤ ε := min_le_left _ _
  have hηU : η ≤ ((family s).complexPotentialDataU hs).radius :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hηV : η ≤ ((family s).complexPotentialDataV hs).radius :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₀,hδ₀,hclose⟩ := finite_power_pointwise_log_limit family hlJ huJ hm hA hB
    (show 0 < η/4 by positivity)
  let δ := min δ₀ (min (s-l) (min (u-s) (min (η/(4*C)) (min ((ε/2)^2) (ε/2)))))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hbds : δ ≤ δ₀ ∧ δ ≤ s-l ∧ δ ≤ u-s ∧ δ ≤ η/(4*C) ∧
      δ ≤ (ε/2)^2 ∧ δ ≤ ε/2 := by
    simpa only [le_min_iff] using (show δ ≤
      min δ₀ (min (s-l) (min (u-s) (min (η/(4*C)) (min ((ε/2)^2) (ε/2))))) from le_rfl)
  refine ⟨δ,hδ,?_⟩
  intro p q σ hp hq hpd hqd hσ a
  have hσJ : σ ∈ Icc l u := by
    have habs := abs_le.mp hσ
    constructor <;> linarith [hbds.2.1,hbds.2.2.1]
  have hCv : C*|σ-s| ≤ η/4 := by
    have hh := (le_div_iff₀ (show 0 < 4*C by positivity)).mp
      (hσ.trans hbds.2.2.2.1)
    nlinarith
  have hnear := hclose p q σ hp hq (hpd.trans hbds.1) (hqd.trans hbds.1) hσJ a
  have hpoint (r : ℝ) (hr : 0 ≤ r) :
      |a.u r-(family s).u r| ≤ (η/2)*radialLogWeight r ∧
      |a.v r-(family s).v r| ≤ (η/2)*radialLogWeight r := by
    have hv := hvary s ⟨hl.le,hu.le⟩ σ hσJ r hr
    have hmul := mul_le_mul_of_nonneg_right hCv (radialLogWeight_pos hr).le
    have hu' := abs_add_le (a.u r-(family σ).u r) ((family σ).u r-(family s).u r)
    have hv' := abs_add_le (a.v r-(family σ).v r) ((family σ).v r-(family s).v r)
    rw [sub_add_sub_cancel] at hu' hv'
    constructor <;> nlinarith [(hnear r hr).1,(hnear r hr).2,hv.1,hv.2]
  let yu := weightedRealProfile ((family s).complexPotentialDataU hs)
    (fun r => a.u r-(family s).u r)
    (a.equation_u.continuous.sub (family s).equation_u.continuous)
    (η/2) (by positivity) (fun r hr => (hpoint r hr).1)
  let yv := weightedRealProfile ((family s).complexPotentialDataV hs)
    (fun r => a.v r-(family s).v r)
    (a.equation_v.continuous.sub (family s).equation_v.continuous)
    (η/2) (by positivity) (fun r hr => (hpoint r hr).2)
  have hnu : ‖yu‖ ≤ η/2 := weightedRealProfile_norm _ _ _ _ _ _
  have hnv : ‖yv‖ ≤ η/2 := weightedRealProfile_norm _ _ _ _ _ _
  have heu (r : Ici (0:ℝ)) : yu r=
    (((a.u r-(family s).u r:ℝ):ℂ)/(globalLogWeight (family s).sourceMajorant r:ℂ)) := rfl
  have hev (r : Ici (0:ℝ)) : yv r=
    (((a.v r-(family s).v r:ℝ):ℂ)/(globalLogWeight (family s).sourceMajorant r:ℂ)) := rfl
  have ht : Real.sqrt (1/p) < ε := by
    have hh : Real.sqrt (1/p) ≤ ε/2 := (Real.sqrt_le_iff).mpr
      ⟨by positivity,hpd.trans hbds.2.2.2.2.1⟩
    linarith
  have hu' : Real.sqrt (1/q) < ε := by
    have hh : Real.sqrt (1/q) ≤ ε/2 := (Real.sqrt_le_iff).mpr
      ⟨by positivity,hqd.trans hbds.2.2.2.2.1⟩
    linarith
  have hz : (((Real.sqrt (1/p),Real.sqrt (1/q)),σ-s),(yu,yv)) ∈
      Metric.ball (0:SquaredBranchParameter × ComplexProfilePair) ε := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact max_lt (max_lt (max_lt ht hu') (by linarith [hbds.2.2.2.2.2]))
      (max_lt (by linarith) (by linarith))
  have hres := (family s).squaredEquation_of_power_profiles a hs hp hq
    (Real.sq_sqrt (one_div_pos.mpr hp).le) (Real.sq_sqrt (one_div_pos.mpr hq).le)
    (yu,yv) (by exact hnu.trans (by linarith)) (by exact hnv.trans (by linarith)) heu hev
  have heq := (hunique hz).mp hres
  intro r
  rw [heq]
  exact ⟨heu r,hev r⟩

end RadialPower

#print axioms RadialPower.squaredBranch_matches_power_family
