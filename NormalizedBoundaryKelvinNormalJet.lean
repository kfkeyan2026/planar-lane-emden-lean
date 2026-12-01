import NormalizedBoundaryKelvinLaplacian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace PlanarPDE.NormalizedBoundary

private lemma second_deriv_congr
    {f g : ℝ → Plane} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) :
    deriv (deriv f) x = deriv (deriv g) x := by
  have hd : deriv f =ᶠ[𝓝 x] deriv g := by
    filter_upwards [eventually_eventually_nhds.2 h] with y hy
    exact (show f =ᶠ[𝓝 y] g from hy).deriv_eq
  exact hd.deriv_eq

private lemma second_deriv_smul
    {q : ℝ → ℝ} {f : ℝ → Plane} {x : ℝ}
    (hq : ContDiffAt ℝ 2 q x)
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t => q t • f t)) x =
      (q x • deriv (deriv f) x + deriv q x • deriv f x) +
        (deriv q x • deriv f x + deriv (deriv q) x • f x) := by
  have dq := (hq.differentiableAt (by norm_num)).hasDerivAt
  have df := (hf.differentiableAt (by norm_num)).hasDerivAt
  have ddq :=
    ((hq.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have ddf :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have he :
      deriv (fun t => q t • f t) =ᶠ[𝓝 x]
        (fun t => q t • deriv f t + deriv q t • f t) := by
    filter_upwards [hq.eventually (by norm_num),
      hf.eventually (by norm_num)] with t hqt hft
    exact ((hqt.differentiableAt (by norm_num)).hasDerivAt.smul
      (hft.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [he.deriv_eq]
  exact ((dq.smul ddf).add (ddq.smul df)).deriv

private lemma second_deriv_norm_sq
    {g : ℝ → Plane} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun t => ‖g t‖ ^ 2)) x =
      2 * (⟪g x, deriv (deriv g) x⟫_ℝ + ‖deriv g x‖ ^ 2) := by
  have dg := (hg.differentiableAt (by norm_num)).hasDerivAt
  have ddg :=
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have he :
      deriv (fun t => ‖g t‖ ^ 2) =ᶠ[𝓝 x]
        (fun t => 2 * ⟪g t, deriv g t⟫_ℝ) := by
    filter_upwards [hg.eventually (by norm_num)] with t hgt
    exact (hgt.differentiableAt (by norm_num)).hasDerivAt.norm_sq.deriv
  rw [he.deriv_eq]
  simpa only [real_inner_self_eq_norm_sq] using
    ((dg.inner ℝ ddg).const_mul 2).deriv

theorem curve_inversion_normal_jet
    (gamma : ℝ → Plane) (n : Plane) (a : ℝ)
    (ha : 0 < a) (hn : ‖n‖ = 1)
    (hgamma : ContDiffAt ℝ 2 gamma 0)
    (htangent : ⟪n, deriv gamma 0⟫_ℝ = 0) :
    let c := gamma 0 - a • n
    let J := fun t : ℝ => EuclideanGeometry.inversion c a (gamma t)
    J 0 = gamma 0 ∧
      deriv J 0 = deriv gamma 0 ∧
      ⟪n, deriv (deriv J) 0⟫_ℝ =
        -⟪n, deriv (deriv gamma) 0⟫_ℝ -
          (2 / a) * ‖deriv gamma 0‖ ^ 2 := by
  let c : Plane := gamma 0 - a • n
  let J : ℝ → Plane :=
    fun t => EuclideanGeometry.inversion c a (gamma t)
  let g : ℝ → Plane := fun t => gamma t - c
  let f : ℝ → Plane := fun t => J t - c
  let q : ℝ → ℝ := fun t => ‖g t‖ ^ 2
  change J 0 = gamma 0 ∧ deriv J 0 = deriv gamma 0 ∧
    ⟪n, deriv (deriv J) 0⟫_ℝ =
      -⟪n, deriv (deriv gamma) 0⟫_ℝ -
        (2 / a) * ‖deriv gamma 0‖ ^ 2

  have hg : ContDiffAt ℝ 2 g 0 :=
    hgamma.sub contDiffAt_const
  have hg0 : g 0 = a • n := by
    dsimp [g, c]
    abel
  have hnorm : ‖g 0‖ = a := by
    rw [hg0, norm_smul, hn, Real.norm_eq_abs, abs_of_pos ha, mul_one]
  have hneq : gamma 0 ≠ c := by
    intro he
    have hz : ‖g 0‖ = 0 := by simp [g, he]
    rw [hnorm] at hz
    exact ha.ne' hz
  have hJ : ContDiffAt ℝ 2 J 0 :=
    contDiffAt_const.inversion contDiffAt_const hgamma hneq
  have hf : ContDiffAt ℝ 2 f 0 :=
    hJ.sub contDiffAt_const
  have hq : ContDiffAt ℝ 2 q 0 := hg.norm_sq ℝ

  have hJ0 : J 0 = gamma 0 := by
    change EuclideanGeometry.inversion c a (gamma 0) = gamma 0
    simp only [EuclideanGeometry.inversion, dist_eq_norm,
      vsub_eq_sub, vadd_eq_add]
    change (a / ‖g 0‖) ^ 2 • g 0 + c = gamma 0
    rw [hnorm, div_self ha.ne', one_pow, one_smul]
    dsimp [g]
    abel
  have hf0 : f 0 = a • n := by
    change J 0 - c = a • n
    rw [hJ0]
    exact hg0
  have hq0 : q 0 = a ^ 2 := by
    change ‖g 0‖ ^ 2 = a ^ 2
    rw [hnorm]

  have hgderiv : deriv g = deriv gamma := by
    dsimp [g]
    exact deriv_sub_const_fun c
  have hfderiv : deriv f = deriv J := by
    dsimp [f]
    exact deriv_sub_const_fun c
  have hqfirst : deriv q 0 = 0 := by
    have he := (hg.differentiableAt (by norm_num)).hasDerivAt.norm_sq.deriv
    change deriv q 0 = 2 * ⟪g 0, deriv g 0⟫_ℝ at he
    rw [he, hg0, hgderiv]
    simp only [inner_smul_left, conj_trivial, htangent, mul_zero]
  have hqsecond :
      deriv (deriv q) 0 =
        2 * (a * ⟪n, deriv (deriv gamma) 0⟫_ℝ +
          ‖deriv gamma 0‖ ^ 2) := by
    have he := second_deriv_norm_sq hg
    change deriv (deriv q) 0 = _ at he
    rw [hg0, hgderiv] at he
    simpa only [inner_smul_left, conj_trivial] using he

  have hqn : ∀ᶠ t in 𝓝 (0 : ℝ), q t ≠ 0 :=
    hq.continuousAt.eventually_ne (by
      rw [hq0]
      exact pow_ne_zero 2 ha.ne')
  have hidentity :
      (fun t => q t • f t) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => a ^ 2 • g t) := by
    filter_upwards [hqn] with t ht
    have hgt : ‖g t‖ ≠ 0 := by
      intro he
      apply ht
      simp [q, he]
    have hcoeff : q t * (a / ‖g t‖) ^ 2 = a ^ 2 := by
      dsimp [q]
      field_simp
    change q t • (EuclideanGeometry.inversion c a (gamma t) - c) =
      a ^ 2 • g t
    simp only [EuclideanGeometry.inversion, dist_eq_norm,
      vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
    change q t • ((a / ‖g t‖) ^ 2 • g t) = a ^ 2 • g t
    rw [smul_smul, hcoeff]

  have dg := (hg.differentiableAt (by norm_num)).hasDerivAt
  have df := (hf.differentiableAt (by norm_num)).hasDerivAt
  have dq := (hq.differentiableAt (by norm_num)).hasDerivAt
  have hfirst :
      a ^ 2 • deriv J 0 = a ^ 2 • deriv gamma 0 := by
    have he := hidentity.deriv_eq
    change deriv (q • f) 0 = deriv (fun t => a ^ 2 • g t) 0 at he
    have hc :
        deriv (fun t => a ^ 2 • g t) 0 = a ^ 2 • deriv g 0 := by
      change deriv (a ^ 2 • g) 0 = a ^ 2 • deriv g 0
      exact (dg.const_smul (a ^ 2)).deriv
    rw [(dq.smul df).deriv, hc] at he
    simpa only [hq0, hqfirst, zero_smul, add_zero,
      hfderiv, hgderiv] using he
  have hJfirst : deriv J 0 = deriv gamma 0 := by
    have he := congrArg (fun w : Plane => (a ^ 2)⁻¹ • w) hfirst
    simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ha.ne'),
      one_smul] using he

  have hsecond :
      a ^ 2 • deriv (deriv J) 0 +
        deriv (deriv q) 0 • (a • n) =
      a ^ 2 • deriv (deriv gamma) 0 := by
    have he := second_deriv_congr hidentity
    rw [second_deriv_smul hq hf,
      second_deriv_smul
        (contDiffAt_const :
          ContDiffAt ℝ 2 (fun _ : ℝ => a ^ 2) 0) hg] at he
    simpa only [hq0, hqfirst, hf0, hfderiv, hgderiv,
      deriv_const, deriv_const', zero_smul, add_zero, zero_add] using he

  refine ⟨hJ0, hJfirst, ?_⟩
  have hinner := congrArg (fun w : Plane => ⟪n, w⟫_ℝ) hsecond
  simp only [inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hinner
  rw [hqsecond] at hinner
  have hcancel :
      a * (a * ⟪n, deriv (deriv J) 0⟫_ℝ +
        a * ⟪n, deriv (deriv gamma) 0⟫_ℝ +
          2 * ‖deriv gamma 0‖ ^ 2) = 0 := by
    nlinarith [hinner]
  have hrel := (mul_eq_zero.mp hcancel).resolve_left ha.ne'
  field_simp
  nlinarith [hrel]

end PlanarPDE.NormalizedBoundary
