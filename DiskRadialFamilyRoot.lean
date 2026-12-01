import DiskRadialFamilyContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem shooting_radius_brackets {p q : ℝ} (family : ∀ s, Solution p q s)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ s₀ > 0, s₀ < 4 ∧ shootingRadiusU family s₀ < shootingRadiusV family s₀ ∧
      shootingRadiusV family 4 < shootingRadiusU family 4 := by
  let c := positivePower p (1/2)
  have hc : 0 < c := positivePower_pos (by norm_num)
  have hc1 : c ≤ 1 := by
    have hh := positivePower_mono hp.le (show (1:ℝ)/2 ≤ 1 by norm_num)
    simpa [c,positivePower] using hh
  let s₀ := c/8
  have hs : 0 < s₀ := div_pos hc (by norm_num)
  have hs1 : s₀ ≤ 1 := by dsimp [s₀]; linarith
  have hs4 : s₀ < 4 := by dsimp [s₀]; linarith
  have hpow : positivePower q s₀ ≤ 1 := by
    have hh := positivePower_mono hq.le hs1
    simpa [positivePower] using hh
  have hsmall := small_shooting_bracket (family s₀) hp.le hq.le hs (R:=1) (by norm_num)
    (by norm_num; linarith) (by dsimp [s₀,c]; nlinarith [hc])
  have hlarge := large_shooting_bracket (family 4) hp.le hq.le (by norm_num) (R:=2) (by norm_num)
    (by norm_num) (by
      have hh := positivePower_strict hq (show (0:ℝ)<2 by norm_num) (show (1:ℝ)<2 by norm_num)
      norm_num [positivePower] at hh ⊢
      exact hh)
  refine ⟨s₀,hs,hs4,?_,?_⟩
  · simpa only [shootingRadiusU,shootingRadiusV,dif_pos hs] using hsmall.1.trans hsmall.2
  · simpa only [shootingRadiusU,shootingRadiusV,dif_pos (show (0:ℝ)<4 by norm_num)]
      using hlarge.1.trans hlarge.2

theorem shooting_radius_difference_strict {p q : ℝ} (family : ∀ s, Solution p q s)
    (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (fun s => shootingRadiusU family s-shootingRadiusV family s) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs
  change 0 < s₁ at hs₁
  change 0 < s₂ at hs₂
  have hh := radius_ordering (family s₁) (family s₂) hp hq hs₁ hs
  simp only [shootingRadiusU,shootingRadiusV,dif_pos hs₁,dif_pos hs₂]
  linarith [hh.1,hh.2]

/-- The shooting parameter and common radius are constructed by the
intermediate value theorem from actual positive-part solutions. -/
theorem simultaneous_zero_exists_unique {p q : ℝ} (family : ∀ s, Solution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    ∃ s > 0, ∃ R > 0, (family s).u R=0 ∧ (family s).v R=0 ∧
      (∀ r ∈ Ico 0 R, 0 < (family s).u r ∧ 0 < (family s).v r) ∧
      (∀ t > 0, ∀ T > 0, (family t).u T=0 → (family t).v T=0 → t=s ∧ T=R) := by
  have hp0 := lt_trans zero_lt_one hp
  have hq0 := lt_trans zero_lt_one hq
  obtain ⟨s₀,hs₀,hs4,hneg,hpos⟩ := shooting_radius_brackets family hp0 hq0
  have hc := shooting_radii_continuous family hp hq
  let F := fun s => shootingRadiusU family s-shootingRadiusV family s
  have hFc : ContinuousOn F (Icc s₀ 4) := (hc.1.sub hc.2).mono (fun t ht => hs₀.trans_le ht.1)
  obtain ⟨s,hsI,hFs⟩ := intermediate_value_Icc hs4.le hFc
    (show (0:ℝ) ∈ Icc (F s₀) (F 4) from ⟨by dsimp [F]; linarith,by dsimp [F]; linarith⟩)
  have hs : 0 < s := hs₀.trans_le hsI.1
  have heq : radiusU (family s) hs=radiusV (family s) hs := by
    simpa only [F,shootingRadiusU,shootingRadiusV,dif_pos hs,sub_eq_zero] using hFs
  have hu := radiusU_spec (family s) hs
  have hv := radiusV_spec (family s) hs
  refine ⟨s,hs,radiusU (family s) hs,hu.1,hu.2.1,?_,?_,?_⟩
  · rw [heq]; exact hv.2.1
  · intro r hr
    exact ⟨hu.2.2.2.1 r hr,hv.2.2.2.1 r (by simpa only [←heq] using hr)⟩
  · intro t ht T hT huT hvT
    have htu := (radiusU_spec (family t) ht).2.2.1 T hT.le huT
    have htv := (radiusV_spec (family t) ht).2.2.1 T hT.le hvT
    have hFt : F t=0 := by
      simp only [F,shootingRadiusU,shootingRadiusV,dif_pos ht,←htu,←htv,sub_self]
    have hts : t=s := (shooting_radius_difference_strict family hp0 hq0).injOn ht hs (hFt.trans hFs.symm)
    subst t
    exact ⟨rfl,htu⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.shooting_radius_brackets
#print axioms DiskRadialFamily.shooting_radius_difference_strict
#print axioms DiskRadialFamily.simultaneous_zero_exists_unique

