import DiskRadialFamilyExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem Solution.negative_equation_u {p q s : ℝ} (sol : Solution p q s) :
    RegularEquation (fun r => -sol.u r) (fun r => -sol.du r)
      (fun r => positivePower p (sol.v r)) := by
  simpa only [neg_neg] using sol.equation_u.neg

theorem Solution.negative_equation_v {p q s : ℝ} (sol : Solution p q s) :
    RegularEquation (fun r => -sol.v r) (fun r => -sol.dv r)
      (fun r => positivePower q (sol.u r)) := by
  simpa only [neg_neg] using sol.equation_v.neg

theorem Solution.strict_and_limits {p q s : ℝ} (sol : Solution p q s) (hs : 0 < s) :
    StrictAntiOn sol.u (Ici 0) ∧ StrictAntiOn sol.v (Ici 0) ∧
    Tendsto sol.u atTop atBot ∧ Tendsto sol.v atTop atBot ∧
    (∀ r > 0, 0 < -r*sol.du r ∧ 0 < -r*sol.dv r) := by
  have hfu : 0 < positivePower p (sol.v 0) := by
    rw [sol.initial_v]; exact positivePower_pos zero_lt_one
  have hfv : 0 < positivePower q (sol.u 0) := by
    rw [sol.initial_u]; exact positivePower_pos hs
  have hu := sol.negative_equation_u.strictMono_of_center (fun r _ => positivePower_nonneg _ _) hfu
  have hv := sol.negative_equation_v.strictMono_of_center (fun r _ => positivePower_nonneg _ _) hfv
  have hlimU := sol.negative_equation_u.tendsto_atTop_of_center (fun r _ => positivePower_nonneg _ _) hfu
  have hlimV := sol.negative_equation_v.tendsto_atTop_of_center (fun r _ => positivePower_nonneg _ _) hfv
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    have hh := hu hx hy hxy
    change -sol.u x < -sol.u y at hh
    linarith
  · intro x hx y hy hxy
    have hh := hv hx hy hxy
    change -sol.v x < -sol.v y at hh
    linarith
  · simpa only [Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp hlimU
  · simpa only [Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp hlimV
  · intro r hr
    have hdu := sol.negative_equation_u.slope_pos_of_center (fun t _ => positivePower_nonneg _ _) hfu hr
    have hdv := sol.negative_equation_v.slope_pos_of_center (fun t _ => positivePower_nonneg _ _) hfv hr
    constructor
    · simpa only [neg_mul,mul_neg] using mul_pos hr hdu
    · simpa only [neg_mul,mul_neg] using mul_pos hr hdv

theorem unique_positive_zero {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hf0 : 0 < f 0) (hanti : StrictAntiOn f (Ici 0)) (hlim : Tendsto f atTop atBot) :
    ∃ R > 0, f R=0 ∧ (∀ r ≥ 0, f r=0 → r=R) ∧
      (∀ r ∈ Ico 0 R, 0 < f r) ∧ (∀ r > R, f r < 0) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_atBot (0:ℝ)))
  let S := max T 1
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfS : f S < 0 := hT S (le_max_left _ _)
  obtain ⟨R,hRI,hR⟩ := intermediate_value_Icc' hS.le
    (hc.mono (fun _ ht => ht.1)) (show (0:ℝ) ∈ Icc (f S) (f 0) from ⟨hfS.le,hf0.le⟩)
  have hRp : 0 < R := by
    by_contra hnot
    have he : R=0 := le_antisymm (le_of_not_gt hnot) hRI.1
    rw [he] at hR
    linarith
  refine ⟨R,hRp,hR,?_,?_,?_⟩
  · intro r hr hz
    exact (hanti.injOn hr hRp.le (hz.trans hR.symm))
  · intro r hr
    have hh := hanti hr.1 hRp.le hr.2
    simpa only [hR] using hh
  · intro r hr
    have hh := hanti hRp.le (hRp.le.trans hr.le) hr
    simpa only [hR] using hh

theorem Solution.unique_zero_radii {p q s : ℝ} (sol : Solution p q s) (hs : 0 < s) :
    (∃ R > 0, sol.u R=0 ∧ (∀ r ≥ 0, sol.u r=0 → r=R) ∧
      (∀ r ∈ Ico 0 R, 0 < sol.u r) ∧ (∀ r > R, sol.u r < 0)) ∧
    (∃ R > 0, sol.v R=0 ∧ (∀ r ≥ 0, sol.v r=0 → r=R) ∧
      (∀ r ∈ Ico 0 R, 0 < sol.v r) ∧ (∀ r > R, sol.v r < 0)) := by
  have hh := sol.strict_and_limits hs
  exact ⟨unique_positive_zero sol.equation_u.continuous (by rw [sol.initial_u]; exact hs) hh.1 hh.2.2.1,
    unique_positive_zero sol.equation_v.continuous (by rw [sol.initial_v]; norm_num) hh.2.1 hh.2.2.2.1⟩

def radiusU {p q s : ℝ} (sol : Solution p q s) (hs : 0 < s) : ℝ :=
  (sol.unique_zero_radii hs).1.choose

def radiusV {p q s : ℝ} (sol : Solution p q s) (hs : 0 < s) : ℝ :=
  (sol.unique_zero_radii hs).2.choose

theorem radiusU_spec {p q s : ℝ} (sol : Solution p q s) (hs : 0 < s) :
    0 < radiusU sol hs ∧ sol.u (radiusU sol hs)=0 ∧
      (∀ r ≥ 0, sol.u r=0 → r=radiusU sol hs) ∧
      (∀ r ∈ Ico 0 (radiusU sol hs), 0 < sol.u r) ∧
      (∀ r > radiusU sol hs, sol.u r < 0) :=
  (sol.unique_zero_radii hs).1.choose_spec

theorem radiusV_spec {p q s : ℝ} (sol : Solution p q s) (hs : 0 < s) :
    0 < radiusV sol hs ∧ sol.v (radiusV sol hs)=0 ∧
      (∀ r ≥ 0, sol.v r=0 → r=radiusV sol hs) ∧
      (∀ r ∈ Ico 0 (radiusV sol hs), 0 < sol.v r) ∧
      (∀ r > radiusV sol hs, sol.v r < 0) :=
  (sol.unique_zero_radii hs).2.choose_spec

theorem Solution.zero_transverse {p q s : ℝ} (sol : Solution p q s) (hs : 0 < s) :
    sol.du (radiusU sol hs) < 0 ∧ sol.dv (radiusV sol hs) < 0 := by
  have hU := (sol.strict_and_limits hs).2.2.2.2 _ (radiusU_spec sol hs).1
  have hV := (sol.strict_and_limits hs).2.2.2.2 _ (radiusV_spec sol hs).1
  constructor
  · nlinarith [hU.1,(radiusU_spec sol hs).1]
  · nlinarith [hV.2,(radiusV_spec sol hs).1]

end DiskRadialFamily
#print axioms DiskRadialFamily.Solution.strict_and_limits
#print axioms DiskRadialFamily.unique_positive_zero
#print axioms DiskRadialFamily.Solution.unique_zero_radii
#print axioms DiskRadialFamily.Solution.zero_transverse
