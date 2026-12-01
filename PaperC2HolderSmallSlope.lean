import PaperC2HolderInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace PlanarArxiv.BoundaryGeometry
namespace HolderGeometry

open RadialPower
open RadialPower.ProjectedLinear
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open PlanarPDE.NormalizedBoundary

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => RadialPower.ProjectionBoundaryRegularity.UpperHalfPlane

/-- The original C2 graph and a Holder germ of its actual second derivative. -/
def C2alphaGraphBoundaryAt (α : ℝ≥0) (Ω : Set E) (x : E) : Prop :=
  ∃ (e : E ≃ₗᵢ[ℝ] E) (a : E) (ψ : ℝ → ℝ) (I : Set ℝ) (W : Set E) (c : ℝ),
    IsOpen W ∧ IsOpen I ∧ ContDiffOn ℝ 2 ψ I ∧ c ∈ I ∧
    euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W ∧
    Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) = x ∧
    (∀ y ∈ W, Rigid.chart e a y ∈ Ω ↔ ψ (y 0) < y 1) ∧
    HolderGerm α (deriv (deriv ψ)) c

theorem C2alphaGraphBoundaryAt.to_C2 {α : ℝ≥0} {Ω : Set E} {x : E}
    (h : C2alphaGraphBoundaryAt α Ω x) : C2GraphBoundaryAt Ω x := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hb,he,hd,hH⟩ := h
  exact ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hb,he,hd⟩

private theorem affine_second_deriv_germ {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {ψ : ℝ → ℝ} {c : ℝ} (hψ : ContDiffAt ℝ 2 ψ c)
    (hH : HolderGerm α (deriv (deriv ψ)) c) (a b : ℝ) :
    HolderGerm α (deriv (deriv (fun t => a*(t-c)+b*(ψ t-ψ c)))) c := by
  have he : deriv (fun t => a*(t-c)+b*(ψ t-ψ c)) =ᶠ[𝓝 c]
      (fun t => a+b*deriv ψ t) := by
    filter_upwards [hψ.eventually (by norm_num)] with t ht
    have hd := (((hasDerivAt_id t).sub_const c).const_mul a).add
      (((ht.differentiableAt (by norm_num)).hasDerivAt.sub_const (ψ c)).const_mul b)
    have hd' : HasDerivAt (fun y => a*(y-c)+b*(ψ y-ψ c)) (a+b*deriv ψ t) t := by
      convert! hd using 1
      simp only [mul_one]
    exact hd'.deriv
  have he' : deriv (fun t => a+b*deriv ψ t) =ᶠ[𝓝 c]
      (fun t => b*deriv (deriv ψ) t) := by
    filter_upwards [hψ.eventually (by norm_num)] with t ht
    have hd := (((ht.derivWithin (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt
      one_ne_zero).hasDerivAt.const_mul b).const_add a
    exact hd.deriv
  exact ((HolderGerm.of_contDiffAt hα1 (show ContDiffAt ℝ 1 (fun _ : ℝ => b) c
    from contDiffAt_const)).mul hα hH).of_eventuallyEq (he.deriv.trans he')

private theorem scalar_C2_regraph {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {u v : ℝ → ℝ} {c : ℝ}
    (hu : ContDiffAt ℝ 2 u c) (hv : ContDiffAt ℝ 2 v c)
    (hdu : deriv u c ≠ 0)
    (huH : HolderGerm α (deriv (deriv u)) c)
    (hvH : HolderGerm α (deriv (deriv v)) c) :
    ∃ g τ : ℝ → ℝ,
      ContDiffAt ℝ 2 g (u c) ∧ g (u c) = v c ∧
      HasDerivAt g (deriv v c / deriv u c) (u c) ∧
      (∀ s, g s = v (τ s)) ∧
      (∀ᶠ s in 𝓝 (u c), u (τ s) = s) ∧
      HolderGerm α (deriv (deriv g)) (u c) := by
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hs : HasStrictDerivAt u (deriv u c) c := hu.hasStrictDerivAt hn
  let τ : ℝ → ℝ := hs.localInverse u (deriv u c) c hdu
  have hτ : ContDiffAt ℝ 2 τ (u c) :=
    hu.to_localInverse (hs.hasStrictFDerivAt_equiv hdu).hasFDerivAt hn
  have hleft : ∀ᶠ t in 𝓝 c, τ (u t) = t := hs.eventually_left_inverse hdu
  have hτc : τ (u c) = c := hleft.self_of_nhds
  have hτd : HasDerivAt τ (deriv u c)⁻¹ (u c) := (hs.to_localInverse hdu).hasDerivAt
  have huτ : ContDiffAt ℝ 2 u (τ (u c)) := hτc.symm ▸ hu
  have hvτ : ContDiffAt ℝ 2 v (τ (u c)) := hτc.symm ▸ hv
  have hvd : HasDerivAt v (deriv v c) (τ (u c)) :=
    hτc.symm ▸ (hv.hasStrictDerivAt hn).hasDerivAt
  have hright : u ∘ τ =ᶠ[𝓝 (u c)] id := hs.eventually_right_inverse hdu
  refine ⟨v ∘ τ, τ, hvτ.comp (u c) hτ, ?_, ?_, fun _ => rfl, hright, ?_⟩
  · exact congrArg v hτc
  · simpa only [Function.comp_def, div_eq_mul_inv] using hvd.comp (u c) hτd
  · exact second_deriv_regraph_holder hα hα1 huτ hvτ hτ (hτc.symm ▸ hdu)
      hright (hτc.symm ▸ huH) (hτc.symm ▸ hvH)

private theorem tangent_C2_speed_pos (m : ℝ) :
    0 < tangentCos m + tangentSin m * m := by
  rw [tangentSin_eq_mul]
  have he : tangentCos m + m * tangentCos m * m =
      tangentCos m * (1 + m ^ 2) := by ring
  rw [he]
  exact mul_pos (tangentCos_pos m) (by positivity)

private theorem tangent_C2_curve_regraph {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ c) (hH : HolderGerm α (deriv (deriv ψ)) c) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g 0 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧ HolderGerm α (deriv (deriv g)) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), tangentSide ψ c (s, g s) = 0 := by
  have hX : ContDiffAt ℝ 2 (tangentAbscissa ψ c) c := by
    unfold tangentAbscissa
    fun_prop
  have hY : ContDiffAt ℝ 2 (tangentOrdinate ψ c) c := by
    unfold tangentOrdinate
    fun_prop
  have hdψ := (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hdx : HasDerivAt (tangentAbscissa ψ c)
      (tangentCos (deriv ψ c) + tangentSin (deriv ψ c) * deriv ψ c) c := by
    convert! (((hasDerivAt_id c).sub_const c).const_mul (tangentCos (deriv ψ c))).add
        ((hdψ.sub_const (ψ c)).const_mul (tangentSin (deriv ψ c))) using 1
    simp only [mul_one]
  have hdy : HasDerivAt (tangentOrdinate ψ c) 0 c := by
    have h := (((hasDerivAt_id c).sub_const c).const_mul (-(tangentSin (deriv ψ c)))).add
        ((hdψ.sub_const (ψ c)).const_mul (tangentCos (deriv ψ c)))
    convert! h using 1
    simp only [mul_one, tangentSin_eq_mul]
    ring
  have hdX : deriv (tangentAbscissa ψ c) c ≠ 0 := by
    rw [hdx.deriv]
    exact ne_of_gt (tangent_C2_speed_pos _)
  have hXH : HolderGerm α (deriv (deriv (tangentAbscissa ψ c))) c :=
    affine_second_deriv_germ hα hα1 hψ hH _ _
  have hYH : HolderGerm α (deriv (deriv (tangentOrdinate ψ c))) c :=
    affine_second_deriv_germ hα hα1 hψ hH _ _
  obtain ⟨g, τ, hg, hg0, hgd, hgv, hright, hgH⟩ :=
    scalar_C2_regraph hα hα1 hX hY hdX hXH hYH
  simp only [tangentAbscissa_center, tangentOrdinate_center] at hg hg0 hgd hright hgH
  have hdg : deriv g 0 = 0 := by
    simpa only [hdy.deriv, zero_div] using hgd.deriv
  refine ⟨g, hg, hg0, hdg, hgH, ?_⟩
  filter_upwards [hright] with s hs
  have he := tangent_curve_inverse ψ c (τ s)
  rw [hs, ← hgv s] at he
  dsimp only [tangentSide]
  rw [he.1, he.2, sub_self]

private theorem tangentSide_C2_contDiffAt {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ c) :
    ContDiffAt ℝ 2 (tangentSide ψ c) (0, 0) := by
  unfold tangentSide
  apply ContDiffAt.sub
  · fun_prop
  · have h : ContDiffAt ℝ 2 ψ
        (c + tangentCos (deriv ψ c) * (0 : ℝ) - tangentSin (deriv ψ c) * (0 : ℝ)) := by
      simpa only [mul_zero, add_zero, sub_zero] using hψ
    exact h.comp (0, 0) (by fun_prop)

private theorem tangentSide_C2_vertical_positive {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ c) :
    0 < fderiv ℝ (tangentSide ψ c) (0, 0) (0, 1) := by
  let a := tangentCos (deriv ψ c)
  let b := tangentSin (deriv ψ c)
  let m := deriv ψ c
  have hdψ : HasDerivAt ψ m (c - b * (0 : ℝ)) := by
    simpa only [mul_zero, sub_zero] using (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hi : HasDerivAt (fun t : ℝ => c - b * t) (-b) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) c).sub ((hasDerivAt_id 0).const_mul b) using 1
    simp only [mul_one, zero_sub]
  have ho : HasDerivAt (fun t : ℝ => ψ c + a * t) a 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add (ψ c) using 1
    simp only [mul_one]
  have hd : HasDerivAt (fun t : ℝ => tangentSide ψ c (0, t)) (a + b * m) 0 := by
    convert! ho.sub (hdψ.comp 0 hi) using 1
    · funext t
      simp [tangentSide, a, b, Function.comp_def]
    · ring
  have hpair : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0)
  have hchain :=
    ((tangentSide_C2_contDiffAt hψ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      0 hpair
  have he : fderiv ℝ (tangentSide ψ c) (0, 0) (0, 1) = a + b * m :=
    hchain.unique hd
  rw [he]
  exact tangent_C2_speed_pos m

private theorem tangent_C2_side_regraph {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ c) (hH : HolderGerm α (deriv (deriv ψ)) c) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g 0 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧ HolderGerm α (deriv (deriv g)) 0 ∧
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ),
        (ψ (c + tangentCos (deriv ψ c) * z.1 - tangentSin (deriv ψ c) * z.2) <
          ψ c + tangentSin (deriv ψ c) * z.1 + tangentCos (deriv ψ c) * z.2 ↔
            g z.1 < z.2) := by
  obtain ⟨g, hg, hg0, hdg0, hgH, hgraph⟩ := tangent_C2_curve_regraph hα hα1 hψ hH
  refine ⟨g, hg, hg0, hdg0, hgH, ?_⟩
  have hs := positive_vertical_derivative_regraph_side
    ((tangentSide_C2_contDiffAt hψ).of_le (by norm_num))
    (tangentSide_C2_vertical_positive hψ) hg.continuousAt hg0 hgraph
  simpa only [tangentSide, sub_pos] using hs

private theorem C2_germ_global_extension {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ f =ᶠ[𝓝 c] ψ := by
  obtain ⟨U, hUn, hψU⟩ :=
    hψ.contDiffOn (le_rfl : (2 : WithTop ℕ∞) ≤ 2) (by norm_num)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hUn
  have hψball : ContDiffOn ℝ 2 ψ (ball c δ) := hψU.mono hδU
  let β : ContDiffBump c := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hsupp : tsupport β ⊆ ball c δ := by
    rw [β.tsupport_eq]
    intro y hy
    exact lt_of_le_of_lt (show dist y c ≤ δ / 2 from hy) (by linarith)
  let f : ℝ → ℝ := fun y => β y * ψ y
  refine ⟨f, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ ball c δ
    · exact β.contDiffAt.mul ((hψball y hy).contDiffAt (isOpen_ball.mem_nhds hy))
    · have hn : y ∉ tsupport β := fun ht => hy (hsupp ht)
      have hz : (β : ℝ → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have he : f =ᶠ[𝓝 y] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [hz] with t ht
        simp only [f, ht, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · apply Filter.eventuallyEq_iff_exists_mem.mpr
    refine ⟨ball c (δ / 4), ball_mem_nhds _ (by positivity), ?_⟩
    intro y hy
    change β y * ψ y = ψ y
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

private theorem compact_small_slope_of_global_C2 {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ x, |deriv χ x| ≤ ε) ∧ χ =ᶠ[𝓝 (0 : ℝ)] f := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 2 (fun x : ℝ => b x) := b.contDiff
  obtain ⟨B, hB, hBd, _, _⟩ := compact_C2_graph_slope_control hb b.hasCompactSupport
  let α := ε / (2 * B + 1)
  have hden : 0 < 2 * B + 1 := by positivity
  have hα : 0 < α := div_pos hε hden
  have hdcont : Continuous (deriv f) :=
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv_one
  have hevent : ∀ᶠ x in 𝓝 (0 : ℝ), |deriv f x| < α :=
    hdcont.abs.continuousAt.eventually
      (gt_mem_nhds (by simpa only [hdf0, abs_zero] using hα))
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp hevent
  let r := δ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hlocal : ∀ x : ℝ, |x| ≤ 2 * r → |deriv f x| ≤ α := by
    intro x hx
    have hxin : x ∈ ball (0 : ℝ) δ := by
      change dist x 0 < δ
      rw [Real.dist_eq, sub_zero]
      dsimp [r] at hx
      linarith
    exact (hδb hxin).le
  have hfsmall : ∀ x : ℝ, |x| ≤ 2 * r → |f x| ≤ α * |x| := by
    intro x hx
    have hbder : ∀ y ∈ closedBall (0 : ℝ) (2 * r), ‖deriv f y‖ ≤ α := by
      intro y hy
      exact hlocal y (by simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hy)
    have hm := (convex_closedBall (0 : ℝ) (2 * r)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (hf.differentiable (by norm_num)) y) hbder
      (mem_closedBall_self (by positivity : 0 ≤ 2 * r))
      (show x ∈ closedBall (0 : ℝ) (2 * r) from by
        simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hx)
    simpa only [hf0, sub_zero, Real.norm_eq_abs] using hm
  let χ : ℝ → ℝ := fun x => b (x / r) * f x
  have hχ : ContDiff ℝ 2 χ := (hb.comp (contDiff_id.div_const r)).mul hf
  have hzero : ∀ x : ℝ, 2 * r ≤ |x| → χ x = 0 := by
    intro x hx
    have hh : b (x / r) = 0 := b.zero_of_le_dist (by
      change 2 ≤ dist (x / r) 0
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr]
      exact (le_div_iff₀ hr).2 hx)
    simp only [χ, hh, zero_mul]
  have hsupport : tsupport χ ⊆ closedBall (0 : ℝ) (2 * r) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    by_contra! h
    exact hx (hzero x h.le)
  have hc : HasCompactSupport χ := (isCompact_closedBall (0 : ℝ) (2 * r)).of_isClosed_subset
    (isClosed_tsupport χ) hsupport
  have heq : EqOn χ f (ball 0 r) := by
    intro x hx
    have hbx : b (x / r) = 1 := b.one_of_mem_closedBall (by
      change dist (x / r) 0 ≤ 1
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr]
      apply (div_le_one hr).2
      exact le_of_lt (by simpa only [mem_ball, Real.dist_eq, sub_zero] using hx))
    simp only [χ, hbx, one_mul]
  have he : χ =ᶠ[𝓝 (0 : ℝ)] f := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball 0 r, ball_mem_nhds _ hr, heq⟩
  refine ⟨χ, hχ, hc, ?_, he⟩
  intro x
  by_cases hx : |x| ≤ 2 * r
  · have hdc : deriv χ x =
        (deriv (fun y : ℝ => b y) (x / r) * (1 / r)) * f x +
          b (x / r) * deriv f x := by
      exact (((hb.differentiable (by norm_num)) (x / r)).hasDerivAt.comp x
        ((hasDerivAt_id x).div_const r)).mul
        ((hf.differentiable (by norm_num)) x).hasDerivAt |>.deriv
    rw [hdc]
    calc
      _ ≤ |(deriv (fun y : ℝ => b y) (x / r) * (1 / r)) * f x| +
          |b (x / r) * deriv f x| := abs_add_le _ _
      _ = |deriv (fun y : ℝ => b y) (x / r)| * (1 / r) * |f x| +
          |b (x / r)| * |deriv f x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hr)]
      _ ≤ B * (1 / r) * (α * (2 * r)) + 1 * α := by
        have hbx : |b (x / r)| ≤ 1 := by
          rw [abs_of_nonneg b.nonneg]
          exact b.le_one
        have hfx := (hfsmall x hx).trans (mul_le_mul_of_nonneg_left hx hα.le)
        gcongr
        · exact hBd (x / r)
        · exact hlocal x hx
      _ = ε := by
        dsimp [α]
        field_simp [ne_of_gt hr, ne_of_gt hden]
  · have hn : x ∉ tsupport χ := fun h => hx (by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hsupport h)
    have hezero : χ =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    rw [hezero.deriv_eq, deriv_const, abs_zero]
    exact hε.le

private theorem tangent_C2_compact_small_slope_side {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ c) (hH : HolderGerm α (deriv (deriv ψ)) c) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ t, |deriv χ t| ≤ ε) ∧ χ 0 = 0 ∧ deriv χ 0 = 0 ∧ HolderGerm α (deriv (deriv χ)) 0 ∧
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ),
        (ψ (c + tangentCos (deriv ψ c) * z.1 - tangentSin (deriv ψ c) * z.2) <
          ψ c + tangentSin (deriv ψ c) * z.1 + tangentCos (deriv ψ c) * z.2 ↔
            χ z.1 < z.2) := by
  obtain ⟨g, hg, hg0, hdg0, hgH, hside⟩ := tangent_C2_side_regraph hα hα1 hψ hH
  obtain ⟨f, hf, hfg⟩ := C2_germ_global_extension hg
  obtain ⟨χ, hχ, hcomp, hbound, hχf⟩ :=
    compact_small_slope_of_global_C2 hf (hfg.self_of_nhds.trans hg0)
      (hfg.deriv_eq.trans hdg0) hε
  have he : χ =ᶠ[𝓝 (0 : ℝ)] g := hχf.trans hfg
  have he2 : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), χ z.1 = g z.1 :=
    (continuousAt_fst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (0, 0)).tendsto.eventually he
  refine ⟨χ, hχ, hcomp, hbound, he.self_of_nhds.trans hg0, he.deriv_eq.trans hdg0, hgH.second_deriv_congr he, ?_⟩
  filter_upwards [hside, he2] with z hz hez
  simpa only [hez] using hz

private theorem finite_C2_small_slope_side {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {Ω : Set E} {x : E}
    (hx : C2alphaGraphBoundaryAt α Ω x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : E ≃ₗᵢ[ℝ] E) (χ : ℝ → ℝ),
      ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ t, |deriv χ t| ≤ ε) ∧ χ 0 = 0 ∧ deriv χ 0 = 0 ∧ HolderGerm α (deriv (deriv χ)) 0 ∧
      ∀ᶠ z in 𝓝 (0 : E), Rigid.chart e x z ∈ Ω ↔ χ (z 0) < z 1 := by
  obtain ⟨e, a, ψ, I, W, c, hW, hI, hψ, hc, hb, he, hdom, hH⟩ := hx
  obtain ⟨χ, hχ, hcomp, hbound, hχ0, hdχ0, hχH, hside⟩ :=
    tangent_C2_compact_small_slope_side hα hα1 (hψ.contDiffAt (hI.mem_nhds hc)) hH hε
  let b := euclideanGraphLift ψ (coordinatesToPlane (c, 0))
  let m := deriv ψ c
  have hrot : Continuous (fun z : E => tangentRotation m z + b) :=
    (tangentRotation m).continuous.add continuous_const
  have hWnear : ∀ᶠ z in 𝓝 (0 : E), tangentRotation m z + b ∈ W := by
    have h0 : tangentRotation m (0 : E) + b = b := by simp
    exact hrot.continuousAt.tendsto.eventually (h0.symm ▸ hW.mem_nhds hb)
  have hpair : Continuous (fun z : E => (z 0, z 1)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  have hsideE : ∀ᶠ z in 𝓝 (0 : E),
      ψ (c + tangentCos m * z 0 - tangentSin m * z 1) <
        ψ c + tangentSin m * z 0 + tangentCos m * z 1 ↔ χ (z 0) < z 1 :=
    (show Tendsto (fun z : E => (z 0, z 1)) (𝓝 (0 : E)) (𝓝 ((0, 0) : ℝ × ℝ)) from
      hpair.continuousAt.tendsto).eventually hside
  refine ⟨(tangentRotation m).trans e, χ, hχ, hcomp, hbound, hχ0, hdχ0, hχH, ?_⟩
  filter_upwards [hWnear, hsideE] with z hz hs
  have hcoord := tangentRotation_graph_coordinates ψ c z
  rw [← he, tangentRotation_chart_comp]
  have hd := hdom _ hz
  dsimp only [b, m] at hd
  rw [hcoord.1, hcoord.2] at hd
  exact hd.trans hs

theorem finite_C2alpha_small_slope_chart {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {Ω : Set E} {x : E}
    (hx : C2alphaGraphBoundaryAt α Ω x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : E ≃ₗᵢ[ℝ] E) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ),
      HasCompactSupport χ ∧ (∀ t, |deriv χ t| ≤ ε) ∧
      χ 0 = 0 ∧ deriv χ 0 = 0 ∧ HolderGerm α (deriv (deriv χ)) 0 ∧
      orientedGraphChart e x (hχ.of_le (by norm_num)) 0 = x ∧
      ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball (0 : E) R,
        orientedGraphChart e x (hχ.of_le (by norm_num)) z ∈ Ω ↔ z ∈ HP := by
  obtain ⟨e, χ, hχ, hcomp, hbound, hχ0, hdχ0, hχH, hside⟩ :=
    finite_C2_small_slope_side hα hα1 hx hε
  have hzero : euclideanGraphLift χ (0 : E) = 0 := by
    ext i
    fin_cases i
    · rfl
    · change 0 + χ 0 = 0
      simp only [hχ0, add_zero]
  have hTzero : orientedGraphChart e x (hχ.of_le (by norm_num)) 0 = x := by
    change Rigid.chart e x (euclideanGraphLift χ 0) = x
    rw [hzero, Rigid.chart_apply, map_zero, zero_add]
  have hcont : Continuous (euclideanGraphLift χ) :=
    (euclideanGraphLift_contDiff hχ).continuous
  have hnear : ∀ᶠ z in 𝓝 (0 : E),
      orientedGraphChart e x (hχ.of_le (by norm_num)) z ∈ Ω ↔ z ∈ HP := by
    have h := hcont.continuousAt.tendsto.eventually (hzero.symm ▸ hside)
    filter_upwards [h] with z hz
    change Rigid.chart e x (euclideanGraphLift χ z) ∈ Ω ↔ 0 < z 1
    exact hz.trans (by change χ (z 0) < z 1 + χ (z 0) ↔ 0 < z 1; simp)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨e, χ, hχ, hcomp, hbound, hχ0, hdχ0, hχH, hTzero, R, hR, hball⟩

end HolderGeometry
end PlanarArxiv.BoundaryGeometry
