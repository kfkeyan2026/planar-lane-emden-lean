import DiskRadialFamilyBrackets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem solution_lipschitz {p q s₁ s₂ A r : ℝ} (a : Solution p q s₁) (b : Solution p q s₂)
    (hp : 1 < p) (hq : 1 < q) (hs₁ : s₁ ≤ A) (hs₂ : s₂ ≤ A) (hr : 0 ≤ r) :
    |b.u r-a.u r|+|b.v r-a.v r| ≤ |s₂-s₁| *
      Real.exp ((sourceLipschitzConstant p 1 hp+sourceLipschitzConstant q A hq)*r^2) := by
  let C := sourceLipschitzConstant p 1 hp+sourceLipschitzConstant q A hq
  have hC : 0 ≤ C := add_nonneg (sourceLipschitzConstant_spec p 1 hp).1
    (sourceLipschitzConstant_spec q A hq).1
  have hh := pair_difference_bound (b.equation_u.sub a.equation_u)
    (b.equation_v.sub a.equation_v) hC hr (fun t ht => ?_)
  · simpa only [a.initial_u,b.initial_u,a.initial_v,b.initial_v,sub_self,abs_zero,add_zero] using hh
  · have hu := (sourceLipschitzConstant_spec q A hq).2
      (b.u t) ((b.central_bounds t ht).1.trans hs₂)
      (a.u t) ((a.central_bounds t ht).1.trans hs₁)
    have hv := (sourceLipschitzConstant_spec p 1 hp).2
      (b.v t) (b.central_bounds t ht).2 (a.v t) (a.central_bounds t ht).2
    simp only [neg_sub_neg,abs_sub_comm (positivePower p (a.v t)),
      abs_sub_comm (positivePower q (a.u t))]
    dsimp [C]
    nlinarith [mul_nonneg (sourceLipschitzConstant_spec p 1 hp).1 (abs_nonneg (b.u t-a.u t)),
      mul_nonneg (sourceLipschitzConstant_spec q A hq).1 (abs_nonneg (b.v t-a.v t))]

theorem solution_family_continuous {p q : ℝ} (family : ∀ s, Solution p q s)
    (hp : 1 < p) (hq : 1 < q) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun s => (family s).u r) ∧ Continuous (fun s => (family s).v r) := by
  have hlocal (s : ℝ) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ t, dist t s < δ →
        |(family t).u r-(family s).u r|+|(family t).v r-(family s).v r| < ε := by
    let K := Real.exp ((sourceLipschitzConstant p 1 hp+sourceLipschitzConstant q (s+1) hq)*r^2)
    have hK : 0 < K := Real.exp_pos _
    refine ⟨min 1 (ε/K),lt_min zero_lt_one (div_pos hε hK),?_⟩
    intro t ht
    rw [Real.dist_eq] at ht
    have ht1 := lt_of_lt_of_le ht (min_le_left _ _)
    have htA : t ≤ s+1 := by linarith [(abs_lt.mp ht1).2]
    have hb := solution_lipschitz (family s) (family t) hp hq (by linarith) htA hr
    have hsmall := lt_of_lt_of_le ht (min_le_right _ _)
    have hsmall' : |t-s| * K < ε := (lt_div_iff₀ hK).mp hsmall
    exact hb.trans_lt hsmall'
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro s
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hlocal s ε hε
    refine ⟨δ,hδ,?_⟩
    intro t ht
    rw [Real.dist_eq]
    linarith [hh t ht,abs_nonneg ((family t).v r-(family s).v r)]
  · apply continuous_iff_continuousAt.mpr
    intro s
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hlocal s ε hε
    refine ⟨δ,hδ,?_⟩
    intro t ht
    rw [Real.dist_eq]
    linarith [hh t ht,abs_nonneg ((family t).u r-(family s).u r)]

/-- Continuity of the genuine first zero follows from pointwise parameter
continuity and strict radial decrease; no implicit-function premise is used. -/
theorem zero_radius_continuous {F : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    (hZ : ∀ s > 0, 0 < Z s ∧ F s (Z s)=0)
    (hanti : ∀ s > 0, StrictAntiOn (F s) (Ici 0))
    (hcont : ∀ r ≥ 0, ContinuousOn (fun s => F s r) (Ioi 0)) :
    ContinuousOn Z (Ioi 0) := by
  intro s hs
  have hs0 : 0 < s := hs
  have hz := hZ s hs0
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let a := max 0 (Z s-ε/2)
  let b := Z s+ε/2
  have ha0 : 0 ≤ a := le_max_left _ _
  have haz : a < Z s := max_lt hz.1 (by linarith)
  have hzb : Z s < b := by dsimp [b]; linarith
  have hb0 : 0 ≤ b := hz.1.le.trans hzb.le
  have hfa : 0 < F s a := by
    have hh := hanti s hs0 ha0 hz.1.le haz
    simpa only [hz.2] using hh
  have hfb : F s b < 0 := by
    have hh := hanti s hs0 hz.1.le hb0 hzb
    simpa only [hz.2] using hh
  obtain ⟨δa,hδa,ha⟩ := Metric.continuousWithinAt_iff.mp (hcont a ha0 s hs) (F s a) hfa
  obtain ⟨δb,hδb,hb⟩ := Metric.continuousWithinAt_iff.mp (hcont b hb0 s hs) (-F s b) (neg_pos.mpr hfb)
  refine ⟨min δa δb,lt_min hδa hδb,?_⟩
  intro t ht hdist
  have hta := ha ht (hdist.trans_le (min_le_left _ _))
  have htb := hb ht (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hta htb
  have hfat : 0 < F t a := by linarith [(abs_lt.mp hta).1]
  have hfbt : F t b < 0 := by linarith [(abs_lt.mp htb).2]
  have hzt := hZ t ht
  have hazt : a < Z t := by
    by_contra hnot
    have hh := (hanti t ht).antitoneOn hzt.1.le ha0 (le_of_not_gt hnot)
    rw [hzt.2] at hh
    linarith
  have hztb : Z t < b := by
    by_contra hnot
    have hh := (hanti t ht).antitoneOn hb0 hzt.1.le (le_of_not_gt hnot)
    rw [hzt.2] at hh
    linarith
  rw [Real.dist_eq,abs_lt]
  have halower : Z s-ε/2 ≤ a := le_max_right _ _
  dsimp [b] at hztb
  constructor <;> linarith

def shootingRadiusU {p q : ℝ} (family : ∀ s, Solution p q s) (s : ℝ) : ℝ :=
  if hs : 0 < s then radiusU (family s) hs else 0

def shootingRadiusV {p q : ℝ} (family : ∀ s, Solution p q s) (s : ℝ) : ℝ :=
  if hs : 0 < s then radiusV (family s) hs else 0

theorem shooting_radii_continuous {p q : ℝ} (family : ∀ s, Solution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    ContinuousOn (shootingRadiusU family) (Ioi 0) ∧
      ContinuousOn (shootingRadiusV family) (Ioi 0) := by
  constructor
  · apply zero_radius_continuous (F:=fun s r => (family s).u r)
    · intro s hs
      simp only [shootingRadiusU,dif_pos hs]
      exact ⟨(radiusU_spec (family s) hs).1,(radiusU_spec (family s) hs).2.1⟩
    · exact fun s hs => ((family s).strict_and_limits hs).1
    · exact fun r hr => (solution_family_continuous family hp hq hr).1.continuousOn
  · apply zero_radius_continuous (F:=fun s r => (family s).v r)
    · intro s hs
      simp only [shootingRadiusV,dif_pos hs]
      exact ⟨(radiusV_spec (family s) hs).1,(radiusV_spec (family s) hs).2.1⟩
    · exact fun s hs => ((family s).strict_and_limits hs).2.1
    · exact fun r hr => (solution_family_continuous family hp hq hr).2.continuousOn

end DiskRadialFamily
#print axioms DiskRadialFamily.solution_lipschitz
#print axioms DiskRadialFamily.solution_family_continuous
#print axioms DiskRadialFamily.zero_radius_continuous
#print axioms DiskRadialFamily.shooting_radii_continuous

