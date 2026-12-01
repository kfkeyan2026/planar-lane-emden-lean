import DiskRadialFamilyOrdering

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem radius_ordering {p q s₁ s₂ : ℝ} (a : Solution p q s₁) (b : Solution p q s₂)
    (hp : 0 < p) (hq : 0 < q) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    radiusU a hs₁ < radiusU b (hs₁.trans hs) ∧
    radiusV b (hs₁.trans hs) < radiusV a hs₁ := by
  have horder := solution_ordering a b hp hq hs₁ hs
  have haU := radiusU_spec a hs₁
  have hbU := radiusU_spec b (hs₁.trans hs)
  have haV := radiusV_spec a hs₁
  have hbV := radiusV_spec b (hs₁.trans hs)
  constructor
  · have hh := (horder _ haU.1).1
    rw [haU.2.1] at hh
    by_contra hnot
    have hanti := (b.strict_and_limits (hs₁.trans hs)).1.antitoneOn
      hbU.1.le haU.1.le (le_of_not_gt hnot)
    rw [hbU.2.1] at hanti
    linarith
  · have hh := (horder _ hbV.1).2
    rw [hbV.2.1] at hh
    by_contra hnot
    have hanti := (a.strict_and_limits hs₁).2.1.antitoneOn
      haV.1.le hbV.1.le (le_of_not_gt hnot)
    rw [haV.2.1] at hanti
    linarith

theorem regular_quadratic_upper_on {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    {M R : ℝ} (hR : 0 ≤ R) (hf : ∀ t ∈ Ioo 0 R, f t ≤ M) :
    w R ≤ w 0+M*R^2/4 := by
  have hh := regular_monotoneOn_Icc ((regularEquation_quadratic M).sub h)
    (fun t ht => sub_nonneg.mpr (hf t ht))
  have h0 := hh ⟨le_rfl,hR⟩ ⟨hR,le_rfl⟩ hR
  dsimp at h0
  nlinarith

theorem Solution.quadratic_bounds {p q s : ℝ} (sol : Solution p q s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : ∀ r ≥ 0,
      s-r^2/4 ≤ sol.u r ∧ 1-positivePower q s*r^2/4 ≤ sol.v r := by
  intro r hr
  have hu := sol.negative_equation_u.quadratic_upper (M:=1) (by
    intro t ht
    have hh := positivePower_mono hp (sol.central_bounds t ht).2
    simpa [positivePower] using hh) hr
  have hv := sol.negative_equation_v.quadratic_upper (M:=positivePower q s)
    (fun t ht => positivePower_mono hq (sol.central_bounds t ht).1) hr
  change -sol.u r ≤ -sol.u 0+1*r^2/4 at hu
  change -sol.v r ≤ -sol.v 0+positivePower q s*r^2/4 at hv
  rw [sol.initial_u] at hu
  rw [sol.initial_v] at hv
  constructor <;> linarith

/-- Concrete small-shooting bracket, without assuming a zero-radius ordering. -/
theorem small_shooting_bracket {p q s R : ℝ} (sol : Solution p q s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (hR : 0 < R)
    (hsmall : positivePower q s*R^2/4 ≤ 1/2)
    (hlarge : s < positivePower p (1/2)*R^2/4) :
    radiusU sol hs < R ∧ R < radiusV sol hs := by
  have hv : ∀ r ∈ Icc 0 R, 1/2 ≤ sol.v r := by
    intro r hr
    have hh := (sol.quadratic_bounds hp hq r hr.1).2
    have hpw := positivePower_nonneg q s
    have hsq : r^2 ≤ R^2 := sq_le_sq₀ hr.1 hR.le |>.mpr hr.2
    nlinarith [mul_le_mul_of_nonneg_left hsq hpw]
  have hu := regular_quadratic_upper_on sol.equation_u hR.le (M := -positivePower p (1/2)) (by
    intro t ht
    exact neg_le_neg (positivePower_mono hp (hv t ⟨ht.1.le,ht.2.le⟩)))
  rw [sol.initial_u] at hu
  have huR : sol.u R < 0 := by linarith
  have hvR : 0 < sol.v R := lt_of_lt_of_le (by norm_num) (hv R ⟨hR.le,le_rfl⟩)
  have hU := radiusU_spec sol hs
  have hV := radiusV_spec sol hs
  constructor
  · by_contra hnot
    have hh := (sol.strict_and_limits hs).1.antitoneOn hR.le hU.1.le (le_of_not_gt hnot)
    rw [hU.2.1] at hh
    linarith
  · by_contra hnot
    have hh := (sol.strict_and_limits hs).2.1.antitoneOn hV.1.le hR.le (le_of_not_gt hnot)
    rw [hV.2.1] at hh
    linarith

/-- Concrete large-shooting bracket. -/
theorem large_shooting_bracket {p q s R : ℝ} (sol : Solution p q s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (hR : 0 < R)
    (hsmall : R^2/4 ≤ s/2)
    (hlarge : 1 < positivePower q (s/2)*R^2/4) :
    radiusV sol hs < R ∧ R < radiusU sol hs := by
  have hu : ∀ r ∈ Icc 0 R, s/2 ≤ sol.u r := by
    intro r hr
    have hh := (sol.quadratic_bounds hp hq r hr.1).1
    have hsq : r^2 ≤ R^2 := sq_le_sq₀ hr.1 hR.le |>.mpr hr.2
    linarith
  have hv := regular_quadratic_upper_on sol.equation_v hR.le (M := -positivePower q (s/2)) (by
    intro t ht
    exact neg_le_neg (positivePower_mono hq (hu t ⟨ht.1.le,ht.2.le⟩)))
  rw [sol.initial_v] at hv
  have hvR : sol.v R < 0 := by linarith
  have huR : 0 < sol.u R := lt_of_lt_of_le (by linarith) (hu R ⟨hR.le,le_rfl⟩)
  have hU := radiusU_spec sol hs
  have hV := radiusV_spec sol hs
  constructor
  · by_contra hnot
    have hh := (sol.strict_and_limits hs).2.1.antitoneOn hR.le hV.1.le (le_of_not_gt hnot)
    rw [hV.2.1] at hh
    linarith
  · by_contra hnot
    have hh := (sol.strict_and_limits hs).1.antitoneOn hU.1.le hR.le (le_of_not_gt hnot)
    rw [hU.2.1] at hh
    linarith

end DiskRadialFamily
#print axioms DiskRadialFamily.radius_ordering
#print axioms DiskRadialFamily.Solution.quadratic_bounds
#print axioms DiskRadialFamily.small_shooting_bracket
#print axioms DiskRadialFamily.large_shooting_bracket
