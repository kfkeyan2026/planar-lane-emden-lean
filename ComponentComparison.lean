import PlanarPDE
import PowerExponentComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Asymptotics.Defs

open Set InnerProductSpace DifferentialGeometry.Analysis
open Filter

namespace PlanarPDE

lemma rpow_ratio_power {p q t : ℝ} (ht : 0 ≤ t) (hq : q ≠ 0) :
    (t ^ (p / q)) ^ q = t ^ p := by
  rw [← Real.rpow_mul ht, div_mul_cancel₀ p hq]

/-- The equation itself supplies the power ordering at an interior maximum. -/
lemma Solution.power_order_at_max_uv {D : Domain} {p q : ℝ}
    (s : Solution D p q) {x : Plane} (hx : x ∈ D.region)
    (hm : IsLocalMax (fun y => s.u y - s.v y) x) : (s.u x) ^ q ≤ (s.v x) ^ p := by
  have h := laplacian_nonpos_of_localMax ((s.smooth_u x hx).sub (s.smooth_v x hx)) hm
  change Laplacian.laplacian (s.u - s.v) x ≤ 0 at h
  rw [(s.smooth_u x hx).laplacian_sub (s.smooth_v x hx)] at h
  linarith [s.equation_u x hx,s.equation_v x hx]

lemma Solution.power_order_at_max_vu {D : Domain} {p q : ℝ}
    (s : Solution D p q) {x : Plane} (hx : x ∈ D.region)
    (hm : IsLocalMax (fun y => s.v y - s.u y) x) : (s.v x) ^ p ≤ (s.u x) ^ q := by
  exact s.exchange.power_order_at_max_uv hx hm

/-- Pointwise component comparison under an ordered exponent pair, with a
constant fixed before choosing the exponents or the solution. -/
theorem Solution.component_comparison_ordered {D : Domain} {p q a M : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hpq : p ≤ q) (ha : 0 < a)
    (haratio : a ≤ p / q)
    (hM : ∀ x ∈ closure D.region, s.u x ≤ M ∧ s.v x ≤ M) :
    ∀ x ∈ closure D.region,
      |s.u x - s.v x| ≤ powerComparisonConstant a M * |1 - p / q| := by
  have hq : 0 < q := hp.trans_le hpq
  have hα : p / q ∈ Icc a 1 := ⟨haratio,(div_le_one hq).2 hpq⟩
  have hC : 0 ≤ powerComparisonConstant a M * |1 - p / q| :=
    mul_nonneg (powerComparisonConstant_pos ha).le (abs_nonneg _)
  have hscalar {t : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) :
      |t ^ (p/q) - t| ≤ powerComparisonConstant a M * |1 - p / q| := by
    simpa only [abs_sub_comm (p/q) 1] using power_exponent_lipschitz ha hα ht htM
  intro z hz
  apply abs_le.mpr
  constructor
  · by_cases hpos : 0 < s.v z - s.u z
    · obtain ⟨x,hx,hm,hzmax,_⟩ := positive_maximum_interior D
        (s.continuous_v.sub s.continuous_u)
        (fun x hx => by simp [s.boundary_u x hx,s.boundary_v x hx]) hz hpos
      have hpow := s.power_order_at_max_vu hx hm
      have ht : (s.v x) ^ (p/q) ≤ s.u x :=
        (Real.rpow_le_rpow_iff (Real.rpow_nonneg (s.positive_v x hx).le _)
          (s.positive_u x hx).le hq).mp (by
            rw [rpow_ratio_power (s.positive_v x hx).le hq.ne']
            exact hpow)
      have hbound := hscalar (s.positive_v x hx).le (hM x (subset_closure hx)).2
      have hh := (neg_abs_le ((s.v x) ^ (p/q) - s.v x))
      change s.v z - s.u z ≤ s.v x - s.u x at hzmax
      linarith
    · have h := le_of_not_gt hpos
      linarith
  · by_cases hpos : 0 < s.u z - s.v z
    · obtain ⟨x,hx,hm,hzmax,_⟩ := positive_maximum_interior D
        (s.continuous_u.sub s.continuous_v)
        (fun x hx => by simp [s.boundary_u x hx,s.boundary_v x hx]) hz hpos
      have hpow := s.power_order_at_max_uv hx hm
      have ht : s.u x ≤ (s.v x) ^ (p/q) :=
        (Real.rpow_le_rpow_iff (s.positive_u x hx).le
          (Real.rpow_nonneg (s.positive_v x hx).le _) hq).mp (by
            rw [rpow_ratio_power (s.positive_v x hx).le hq.ne']
            exact hpow)
      have hbound := hscalar (s.positive_v x hx).le (hM x (subset_closure hx)).2
      have hh := (le_abs_self ((s.v x) ^ (p/q) - s.v x))
      change s.u z - s.v z ≤ s.u x - s.v x at hzmax
      linarith
    · exact (le_of_not_gt hpos).trans hC

noncomputable def ratioFloor (lo hi : ℝ) : ℝ := min 1 (min lo (1 / hi))

lemma ratioFloor_pos {lo hi : ℝ} (hl : 0 < lo) (hh : 0 < hi) :
    0 < ratioFloor lo hi := by
  unfold ratioFloor
  positivity

lemma inverse_ratio_gap_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    |1-p/q| ≤ |q/p-1| := by
  have hq : 0 < q := hp.trans_le hpq
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hq).2 hpq)),
    abs_of_nonneg (sub_nonneg.mpr ((one_le_div hp).2 hpq))]
  have h1 : 1-p/q = (q-p)/q := by field_simp
  have h2 : q/p-1 = (q-p)/p := by field_simp
  rw [h1,h2]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hpq) hp hpq

theorem Solution.component_comparison_pointwise {D : Domain} {p q lo hi M : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hq : 0 < q) (hl : 0 < lo)
    (hhi : 0 < hi) (hr : q/p ∈ Icc lo hi)
    (hM : ∀ x ∈ closure D.region, s.u x ≤ M ∧ s.v x ≤ M) :
    ∀ x ∈ closure D.region,
      |s.u x-s.v x| ≤ powerComparisonConstant (ratioFloor lo hi) M * |q/p-1| := by
  have hc := ratioFloor_pos hl hhi
  by_cases hpq : p ≤ q
  · have hα : ratioFloor lo hi ≤ p/q := by
      have ht : 1/hi ≤ p/q := (div_le_div_iff₀ hhi hq).2 (by
        have hh := (div_le_iff₀ hp).1 hr.2
        nlinarith)
      exact (min_le_right _ _ |>.trans (min_le_right _ _)).trans ht
    intro x hx
    exact (s.component_comparison_ordered hp hpq hc hα hM x hx).trans
      (mul_le_mul_of_nonneg_left (inverse_ratio_gap_le hp hpq)
        (powerComparisonConstant_pos hc).le)
  · have hα : ratioFloor lo hi ≤ q/p :=
      (min_le_right _ _ |>.trans (min_le_left _ _)).trans hr.1
    intro x hx
    have h := s.exchange.component_comparison_ordered hq (le_of_not_ge hpq) hc hα
      (fun y hy => ⟨(hM y hy).2,(hM y hy).1⟩) x hx
    simpa only [Solution.exchange,abs_sub_comm (s.v x) (s.u x),abs_sub_comm 1 (q/p)] using h

/-- The uniform norm on the compact closure, written as an actual supremum. -/
noncomputable def uniformNorm (D : Domain) (f : Plane → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' closure D.region)

lemma uniformNorm_le {D : Domain} {f : Plane → ℝ} {C : ℝ}
    (h : ∀ x ∈ closure D.region, |f x| ≤ C) : uniformNorm D f ≤ C := by
  apply csSup_le (D.nonempty.closure.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

/-- Full component-difference estimate with a constant depending only on the
height bound and the fixed compact positive exponent-ratio interval. -/
theorem Solution.component_comparison {D : Domain} {p q lo hi M : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hq : 0 < q) (hl : 0 < lo)
    (hhi : 0 < hi) (hr : q/p ∈ Icc lo hi)
    (hM : peak D s.u + peak D s.v ≤ M) :
    uniformNorm D (fun x => s.u x-s.v x) ≤
      powerComparisonConstant (ratioFloor lo hi) M * |q/p-1| := by
  have hU := peak_pos D s.continuous_u s.positive_u
  have hV := peak_pos D s.continuous_v s.positive_v
  apply uniformNorm_le
  apply s.component_comparison_pointwise hp hq hl hhi hr
  intro x hx
  have hu := le_peak D s.continuous_u hx
  have hv := le_peak D s.continuous_v hx
  constructor <;> linarith

lemma uniformNorm_nonneg {D : Domain} {f : Plane → ℝ}
    (hf : ContinuousOn f (closure D.region)) : 0 ≤ uniformNorm D f := by
  obtain ⟨x,hx⟩ := D.nonempty
  exact (abs_nonneg (f x)).trans (le_peak D hf.abs (subset_closure hx))

lemma uniformNorm_eq_peak_of_nonneg {D : Domain} {f : Plane → ℝ}
    (hf : ∀ x ∈ closure D.region, 0 ≤ f x) : uniformNorm D f = peak D f := by
  unfold uniformNorm peak
  congr 1
  apply Set.image_congr
  intro x hx
  exact abs_of_nonneg (hf x hx)

lemma Solution.uniformNorm_u {D : Domain} {p q : ℝ} (s : Solution D p q) :
    uniformNorm D s.u = peak D s.u :=
  uniformNorm_eq_peak_of_nonneg (fun _ hx => nonneg_on_closure D s.positive_u s.boundary_u hx)

lemma Solution.uniformNorm_v {D : Domain} {p q : ℝ} (s : Solution D p q) :
    uniformNorm D s.v = peak D s.v :=
  uniformNorm_eq_peak_of_nonneg (fun _ hx => nonneg_on_closure D s.positive_v s.boundary_v hx)

theorem Solution.component_comparison_norm {D : Domain} {p q lo hi M : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hq : 0 < q) (hl : 0 < lo)
    (hhi : 0 < hi) (hr : q/p ∈ Icc lo hi)
    (hM : uniformNorm D s.u + uniformNorm D s.v ≤ M) :
    uniformNorm D (fun x => s.u x-s.v x) ≤
      powerComparisonConstant (ratioFloor lo hi) M * |q/p-1| := by
  apply s.component_comparison hp hq hl hhi hr
  simpa only [s.uniformNorm_u,s.uniformNorm_v] using hM

theorem Solution.component_comparison_bounded_gap {D : Domain} {p q lo hi M K : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hq : 0 < q) (hl : 0 < lo)
    (hhi : 0 < hi) (hr : q/p ∈ Icc lo hi)
    (hM : uniformNorm D s.u + uniformNorm D s.v ≤ M) (hgap : |q-p| ≤ K) :
    uniformNorm D (fun x => s.u x-s.v x) ≤
      (powerComparisonConstant (ratioFloor lo hi) M * K) * (1/p) := by
  have h := s.component_comparison_norm hp hq hl hhi hr hM
  have heq : |q/p-1| = |q-p|/p := by
    have ht : q/p-1 = (q-p)/p := by field_simp
    rw [ht,abs_div,abs_of_pos hp]
  rw [heq] at h
  calc
    _ ≤ powerComparisonConstant (ratioFloor lo hi) M * (|q-p|/p) := h
    _ ≤ powerComparisonConstant (ratioFloor lo hi) M * (K/p) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgap hp.le)
        (powerComparisonConstant_pos (ratioFloor_pos hl hhi)).le
    _ = _ := by ring

/-- The final O(p⁻¹) statement of Lemma4.18, with explicitly uniform data. -/
theorem component_comparison_bigO {D : Domain} {p q : ℕ → ℝ} {lo hi M K : ℝ}
    (s : ∀ n, Solution D (p n) (q n)) (hl : 0 < lo) (hhi : 0 < hi)
    (hp : ∀ᶠ n in atTop, 0 < p n) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hr : ∀ᶠ n in atTop, q n / p n ∈ Icc lo hi)
    (hM : ∀ᶠ n in atTop, uniformNorm D (s n).u + uniformNorm D (s n).v ≤ M)
    (hgap : ∀ᶠ n in atTop, |q n-p n| ≤ K) :
    (fun n => uniformNorm D (fun x => (s n).u x-(s n).v x)) =O[atTop]
      (fun n => 1 / p n) := by
  apply Asymptotics.IsBigO.of_bound (powerComparisonConstant (ratioFloor lo hi) M * K)
  filter_upwards [hp,hq,hr,hM,hgap] with n hpn hqn hrn hMn hgn
  have hn : 0 ≤ uniformNorm D (fun x => (s n).u x-(s n).v x) :=
    uniformNorm_nonneg ((s n).continuous_u.sub (s n).continuous_v)
  rw [Real.norm_eq_abs,abs_of_nonneg hn,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hpn)]
  exact (s n).component_comparison_bounded_gap hpn hqn hl hhi hrn hMn hgn

/-- The manuscript's fixed-compact-ratio quantifier, with one constant chosen
before the domain, exponents, and solution. -/
theorem component_comparison_compact (K : Set ℝ) (hK : IsCompact K)
    (hKpos : ∀ r ∈ K, 0 < r) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Domain) (p q : ℝ) (s : Solution D p q),
      0 < p → 0 < q → q/p ∈ K → uniformNorm D s.u+uniformNorm D s.v ≤ M →
      uniformNorm D (fun x => s.u x-s.v x) ≤ C*|q/p-1| := by
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · refine ⟨1,zero_lt_one,?_⟩
    intro D p q s hp hq hr hM
    simp only [hKe,Set.mem_empty_iff_false] at hr
  · obtain ⟨lo,hlo,hmin⟩ := hK.exists_isMinOn hKn continuousOn_id
    obtain ⟨hi,hhi,hmax⟩ := hK.exists_isMaxOn hKn continuousOn_id
    refine ⟨powerComparisonConstant (ratioFloor lo hi) M,
      powerComparisonConstant_pos (ratioFloor_pos (hKpos lo hlo) (hKpos hi hhi)),?_⟩
    intro D p q s hp hq hr hM
    exact s.component_comparison_norm hp hq (hKpos lo hlo) (hKpos hi hhi)
      ⟨hmin hr,hmax hr⟩ hM

end PlanarPDE

#print axioms PlanarPDE.Solution.component_comparison_ordered
#print axioms PlanarPDE.Solution.component_comparison_pointwise
#print axioms PlanarPDE.Solution.component_comparison
#print axioms PlanarPDE.Solution.component_comparison_norm
#print axioms PlanarPDE.Solution.component_comparison_bounded_gap
#print axioms PlanarPDE.component_comparison_bigO
#print axioms PlanarPDE.component_comparison_compact
