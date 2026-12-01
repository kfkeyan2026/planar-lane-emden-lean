import NormalizedBoundaryReflection
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000

noncomputable section

open Set Filter InnerProductSpace Metric
open scoped Topology

namespace PlanarPDE.KnownEntire

open NormalizedBoundary

private theorem directional_segment_order
    {u : Plane → ℝ} (hu : Differentiable ℝ u)
    {e c x : Plane} {r a : ℝ}
    (ha : 0 ≤ a)
    (hx : x ∈ ball c r)
    (hy : x + a • e ∈ ball c r)
    (hd : ∀ z ∈ ball c r, 0 < fderiv ℝ u z e) :
    u x ≤ u (x + a • e) := by
  let γ : ℝ → Plane := fun q => x + q • (a • e)
  let f : ℝ → ℝ := fun q => u (γ q)
  have hγ : ∀ q : ℝ, HasDerivAt γ (a • e) q := by
    intro q
    change HasDerivAt (fun q : ℝ => x + q • (a • e)) (a • e) q
    convert! ((hasDerivAt_id q).smul_const (a • e)).const_add x using 1
    simp only [one_smul]
  have hf : ∀ q : ℝ,
      HasDerivAt f (a * fderiv ℝ u (γ q) e) q := by
    intro q
    simpa [f, Function.comp_def] using
      (hu (γ q)).hasFDerivAt.comp_hasDerivAt q (hγ q)
  have hγmem : ∀ q ∈ Icc (0 : ℝ) 1, γ q ∈ ball c r := by
    intro q hq
    have hc :=
      (convex_ball c r) hx hy
        (sub_nonneg.mpr hq.2) hq.1
        (show (1 - q) + q = 1 by ring)
    convert hc using 1
    dsimp [γ]
    module
  have hmono : MonotoneOn f (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact
        (continuous_iff_continuousAt.mpr
          (fun q => (hf q).continuousAt)).continuousOn
    · exact fun q _ => (hf q).differentiableAt.differentiableWithinAt
    · intro q hq
      rw [(hf q).deriv]
      exact mul_nonneg ha
        (hd (γ q) (hγmem q (interior_subset hq))).le
  have hh := hmono
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    zero_le_one
  simpa [f, γ] using hh

theorem compact_reflection_continuation {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) {e : Plane} (he : ‖e‖ = 1) {s : ℝ}
    (hstrict : ∀ x : Plane, ⟪e,x⟫_ℝ < s →
      u x < u (planeReflection e s x))
    (hderiv : ∀ x : Plane, ⟪e,x⟫_ℝ = s →
      0 < fderiv ℝ u x e)
    {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, s ≤ t → t ≤ s + δ →
      ∀ x : Plane, ‖x‖ ≤ R → ⟪e,x⟫_ℝ ≤ t →
        u x ≤ u (planeReflection e t x) := by
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have huc : Continuous u := hu.continuous
  have hdc : Continuous (fun z : Plane => fderiv ℝ u z e) := by
    have hc : Continuous (fderiv ℝ u) :=
      hu.continuous_fderiv (by norm_num)
    exact hc.clm_apply continuous_const
  have hcoord : Continuous (fun x : Plane => ⟪e,x⟫_ℝ) :=
    continuous_const.inner continuous_id
  have href : Continuous
      (fun p : ℝ × Plane => planeReflection e p.1 p.2) := by
    have hc : Continuous
        (fun p : ℝ × Plane =>
          p.2 + (2 * (p.1 - ⟪e,p.2⟫_ℝ)) • e) := by
      fun_prop
    simpa only [planeReflection_formula he] using hc
  let P : ℝ × Plane → Prop := fun p =>
    ⟪e,p.2⟫_ℝ ≤ p.1 → u p.2 ≤ u (planeReflection e p.1 p.2)
  have hlocal : ∀ x : Plane, ∀ᶠ p in 𝓝 (s, x), P p := by
    intro x
    rcases lt_trichotomy ⟪e,x⟫_ℝ s with hx | hx | hx
    · have hc₁ : Continuous (fun p : ℝ × Plane => u p.2) :=
        huc.comp continuous_snd
      have hc₂ : Continuous
          (fun p : ℝ × Plane => u (planeReflection e p.1 p.2)) :=
        huc.comp href
      have hh : ∀ᶠ p : ℝ × Plane in 𝓝 (s, x),
          u p.2 < u (planeReflection e p.1 p.2) :=
        (isOpen_lt hc₁ hc₂).mem_nhds (hstrict x hx)
      exact hh.mono fun p hp _ => hp.le
    · have hpos : {z : Plane | 0 < fderiv ℝ u z e} ∈ 𝓝 x :=
        hdc.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (hderiv x hx))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpos
      have hfirst : ∀ᶠ p : ℝ × Plane in 𝓝 (s, x),
          p.2 ∈ ball x r :=
        continuous_snd.continuousAt (ball_mem_nhds x hr)
      have hrt : Tendsto
          (fun p : ℝ × Plane => planeReflection e p.1 p.2)
          (𝓝 (s, x)) (𝓝 x) := by
        have ht : Tendsto
            (fun p : ℝ × Plane => planeReflection e p.1 p.2)
            (𝓝 (s, x)) (𝓝 (planeReflection e s x)) :=
          href.continuousAt
        rw [planeReflection_fixed he hx] at ht
        exact ht
      have hsecond : ∀ᶠ p : ℝ × Plane in 𝓝 (s, x),
          planeReflection e p.1 p.2 ∈ ball x r :=
        hrt (ball_mem_nhds x hr)
      filter_upwards [hfirst, hsecond] with p hp hpr
      intro hpt
      have ha : 0 ≤ 2 * (p.1 - ⟪e,p.2⟫_ℝ) := by
        linarith
      rw [planeReflection_formula he] at hpr ⊢
      exact directional_segment_order hud ha hp hpr
        (fun z hz => hball hz)
    · have hc : Continuous
          (fun p : ℝ × Plane => ⟪e,p.2⟫_ℝ) :=
        hcoord.comp continuous_snd
      have hh : ∀ᶠ p : ℝ × Plane in 𝓝 (s, x),
          p.1 < ⟪e,p.2⟫_ℝ :=
        (isOpen_lt continuous_fst hc).mem_nhds hx
      exact hh.mono fun p hp hpt => False.elim (not_lt_of_ge hpt hp)
  let Q : Set Plane → Prop := fun A =>
    ∀ᶠ t in 𝓝 s, ∀ x ∈ A,
      ⟪e,x⟫_ℝ ≤ t → u x ≤ u (planeReflection e t x)
  have hcompact : Q (closedBall (0 : Plane) R) := by
    refine (isCompact_closedBall (0 : Plane) R).induction_on
      (p := Q) ?_ ?_ ?_ ?_
    · change ∀ᶠ t in 𝓝 s, ∀ x ∈ (∅ : Set Plane),
        ⟪e,x⟫_ℝ ≤ t → u x ≤ u (planeReflection e t x)
      exact Filter.Eventually.of_forall (by simp)
    · intro A B hAB hB
      change ∀ᶠ t in 𝓝 s, ∀ x ∈ A,
        ⟪e,x⟫_ℝ ≤ t → u x ≤ u (planeReflection e t x)
      exact hB.mono fun t ht x hx => ht x (hAB hx)
    · intro A B hA hB
      change ∀ᶠ t in 𝓝 s, ∀ x ∈ A ∪ B,
        ⟪e,x⟫_ℝ ≤ t → u x ≤ u (planeReflection e t x)
      filter_upwards [hA, hB] with t htA htB
      intro x hx
      rcases hx with hx | hx
      · exact htA x hx
      · exact htB x hx
    · intro x _
      obtain ⟨U, hU, V, hV, hUV⟩ :=
        mem_nhds_prod_iff.mp (hlocal x)
      refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ?_⟩
      change ∀ᶠ t in 𝓝 s, ∀ y ∈ V,
        ⟪e,y⟫_ℝ ≤ t → u y ≤ u (planeReflection e t y)
      have hUevent : ∀ᶠ t in 𝓝 s, t ∈ U := hU
      filter_upwards [hUevent] with t ht
      intro y hy
      have hh : P (t,y) := hUV (show (t,y) ∈ U ×ˢ V from ⟨ht,hy⟩)
      exact hh
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hcompact
  refine ⟨min (ε / 2) R, lt_min (by positivity) hR, ?_⟩
  intro t hst ht x hx hxt
  have htball : t ∈ ball s ε := by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    have hm : min (ε / 2) R ≤ ε / 2 := min_le_left _ _
    linarith
  apply hεsub htball x
  · simpa only [mem_closedBall, dist_zero_right] using hx
  · exact hxt

end PlanarPDE.KnownEntire
