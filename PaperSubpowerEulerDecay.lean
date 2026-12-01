import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter
open scoped Topology

namespace PlanarArxiv.LogInverse

-- PaperSubpowerEulerDecay

private theorem second_deriv_nonpos_at_contact
    {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have hz : deriv f x = 0 := hm.deriv_eq_zero
  by_contra hn
  have hp : 0 < deriv (deriv f) x := lt_of_not_ge hn
  have he := hdd.isLittleO.bound (half_pos hp)
  have he' :
      ∀ᶠ t in 𝓝 x,
        |deriv f t - deriv f x -
          (t - x) * deriv (deriv f) x| ≤
          (deriv (deriv f) x / 2) * |t - x| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul] using he
  have hnC : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 f t :=
    hf.eventually (by norm_num)
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.eventually_nhds_iff.mp (he'.and (hm.and hnC))
  let y : ℝ := x + δ / 2
  have hxy : x < y := by
    dsimp [y]
    linarith
  have hdist : ∀ t ∈ Icc x y, dist t x < δ := by
    intro t ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp [y] at ht
    linarith [ht.2]
  have hc : ContinuousOn f (Icc x y) := by
    intro t ht
    exact (hnear (hdist t ht)).2.2.continuousAt.continuousWithinAt
  have hdOn : DifferentiableOn ℝ f (Ioo x y) := by
    intro t ht
    exact
      ((hnear (hdist t ⟨ht.1.le, ht.2.le⟩)).2.2.differentiableAt
        (by norm_num)).differentiableWithinAt
  obtain ⟨t, ht, hdt⟩ := exists_deriv_eq_slope f hxy hc hdOn
  have hsmall := (hnear (hdist t ⟨ht.1.le, ht.2.le⟩)).1
  rw [hz, sub_zero, abs_of_pos (sub_pos.mpr ht.1)] at hsmall
  have hlow := (abs_le.mp hsmall).1
  have hdtpos : 0 < deriv f t := by
    have : 0 < (t - x) * deriv (deriv f) x :=
      mul_pos (sub_pos.mpr ht.1) hp
    nlinarith
  have hfy : f y ≤ f x :=
    (hnear (hdist y ⟨hxy.le, le_rfl⟩)).2.1
  have hslope : (f y - f x) / (y - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfy)
      (sub_pos.mpr hxy).le
  rw [← hdt] at hslope
  exact (not_lt_of_ge hslope) hdtpos

private theorem power_derivatives
    (a r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t ^ a)
        (a * r ^ (a - 1)) r ∧
      HasDerivAt (deriv (fun t : ℝ => t ^ a))
        (a * (a - 1) * r ^ (a - 2)) r := by
  have hp : HasDerivAt (fun t : ℝ => t ^ a)
      (a * r ^ (a - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))
  have hn :
      deriv (fun t : ℝ => t ^ a) =ᶠ[𝓝 r]
        (fun t => a * t ^ (a - 1)) := by
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact (Real.hasDerivAt_rpow_const
      (p := a) (Or.inl (ne_of_gt ht))).deriv
  have hpp :
      HasDerivAt (fun t : ℝ => a * t ^ (a - 1))
        (a * (a - 1) * r ^ (a - 2)) r := by
    have hex : a - 1 - 1 = a - 2 := by ring
    have h :=
      (Real.hasDerivAt_rpow_const
        (p := a - 1) (Or.inl (ne_of_gt hr))).const_mul a
    rw [hex] at h
    have hscalar :
        a * ((a - 1) * r ^ (a - 2)) =
          a * (a - 1) * r ^ (a - 2) := by ring
    rw [hscalar] at h
    exact h
  exact ⟨hp, hpp.congr_of_eventuallyEq hn⟩

private theorem power_euler
    (a lam r : ℝ) (hr : 0 < r) :
    a * (a - 1) * r ^ (a - 2) +
        (a * r ^ (a - 1)) / r - lam * r ^ a / r ^ 2 =
      (a ^ 2 - lam) * r ^ (a - 2) := by
  have h1 : r ^ (a - 1) = r ^ a / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  have h2 : r ^ (a - 2) = r ^ a / r ^ 2 := by
    rw [Real.rpow_sub hr, Real.rpow_two]
  rw [h1, h2]
  field_simp
  ring

private theorem upper_power_bound
    {phi : ℝ → ℝ} {lam beta C M D : ℝ}
    (hgap : 0 < lam - beta ^ 2)
    (hDpos : 0 < D)
    (hDM : M < D)
    (hDC : C < (lam - beta ^ 2) * D)
    (hphi : ∀ r : ℝ, 1 ≤ r → ContDiffAt ℝ 2 phi r)
    (hbound1 : |phi 1| ≤ M)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ r : ℝ, R ≤ r → 1 ≤ r → |phi r| ≤ ε * r ^ beta)
    (hODE : ∀ r : ℝ, 1 < r →
      |deriv (deriv phi) r + deriv phi r / r -
        lam * phi r / r ^ 2| ≤ C * r ^ (-beta - 2)) :
    ∀ r : ℝ, 1 ≤ r → phi r ≤ D * r ^ (-beta) := by
  intro x hx
  by_contra hnot
  have hpx : D * x ^ (-beta) < phi x := lt_of_not_ge hnot
  have hxpos : 0 < x := by linarith
  let ε : ℝ := (phi x - D * x ^ (-beta)) / (2 * x ^ beta)
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (sub_pos.mpr hpx)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hxpos _))
  let w : ℝ → ℝ :=
    fun t => phi t - D * t ^ (-beta) - ε * t ^ beta
  have hwx : 0 < w x := by
    have hxpow : x ^ beta ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hxpos beta)
    dsimp [w, ε]
    field_simp
    nlinarith
  have hwone : w 1 < 0 := by
    have hpone : phi 1 ≤ M :=
      (le_abs_self (phi 1)).trans hbound1
    dsimp [w]
    simp only [Real.one_rpow]
    linarith
  obtain ⟨R, hR⟩ := htail (ε / 2) (half_pos hε)
  let b : ℝ := max (max R x) 1
  have hxb : x ≤ b :=
    (le_max_right R x).trans (le_max_left _ _)
  have h1b : 1 ≤ b := le_max_right _ _
  have hRb : R ≤ b :=
    (le_max_left R x).trans (le_max_left _ _)
  have hfar : ∀ t : ℝ, b ≤ t → w t < 0 := by
    intro t ht
    have ht1 : 1 ≤ t := h1b.trans ht
    have htpos : 0 < t := by linarith
    have htR : R ≤ t := hRb.trans ht
    have hpt : phi t ≤ (ε / 2) * t ^ beta :=
      (le_abs_self (phi t)).trans (hR t htR ht1)
    have he : (ε / 2) * t ^ beta ≤ ε * t ^ beta :=
      mul_le_mul_of_nonneg_right (by linarith [hε])
        (Real.rpow_pos_of_pos htpos beta).le
    have hb : 0 < D * t ^ (-beta) :=
      mul_pos hDpos (Real.rpow_pos_of_pos htpos _)
    have hpt' := hpt.trans he
    change phi t - D * t ^ (-beta) - ε * t ^ beta < 0
    linarith only [hpt', hb]
  have hc : ContinuousOn w (Icc 1 b) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hmC : ContDiffAt ℝ 2 (fun s : ℝ => s ^ (-beta)) t :=
      Real.contDiffAt_rpow_const_of_ne (ne_of_gt htpos)
    have hpC : ContDiffAt ℝ 2 (fun s : ℝ => s ^ beta) t :=
      Real.contDiffAt_rpow_const_of_ne (ne_of_gt htpos)
    exact
      (((hphi t ht.1).continuousAt.sub
        (hmC.continuousAt.const_mul D)).sub
        (hpC.continuousAt.const_mul ε)).continuousWithinAt
  obtain ⟨r, hr, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x, hx, hxb⟩ hc
  have hwr : 0 < w r := hwx.trans_le (hmax ⟨hx, hxb⟩)
  have hr1 : 1 < r := by
    by_contra hn
    have : r = 1 := le_antisymm (le_of_not_gt hn) hr.1
    rw [this] at hwr
    linarith
  have hglobal : ∀ t : ℝ, 1 ≤ t → w t ≤ w r := by
    intro t ht
    by_cases htb : t ≤ b
    · exact hmax ⟨ht, htb⟩
    · exact (hfar t (le_of_not_ge htb)).le.trans hwr.le
  have hrpos : 0 < r := by linarith
  obtain ⟨hm, hmm⟩ := power_derivatives (-beta) r hrpos
  obtain ⟨hp, hpp⟩ := power_derivatives beta r hrpos
  have hmC : ContDiffAt ℝ 2 (fun t : ℝ => t ^ (-beta)) r :=
    Real.contDiffAt_rpow_const_of_ne (ne_of_gt hrpos)
  have hpC : ContDiffAt ℝ 2 (fun t : ℝ => t ^ beta) r :=
    Real.contDiffAt_rpow_const_of_ne (ne_of_gt hrpos)
  have hwC : ContDiffAt ℝ 2 w r :=
    ((hphi r hr.1).sub (contDiffAt_const.mul hmC)).sub
      (contDiffAt_const.mul hpC)
  have hlocal : IsLocalMax w r := by
    filter_upwards [eventually_gt_nhds hr1] with t ht
    exact hglobal t ht.le
  have hdphi : HasDerivAt phi (deriv phi r) r :=
    ((hphi r hr.1).differentiableAt (by norm_num)).hasDerivAt
  have hddphi : HasDerivAt (deriv phi) (deriv (deriv phi) r) r :=
    (((hphi r hr.1).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hw :
      HasDerivAt w
        (deriv phi r - D * ((-beta) * r ^ (-beta - 1)) -
          ε * (beta * r ^ (beta - 1))) r :=
    (hdphi.sub (hm.const_mul D)).sub (hp.const_mul ε)
  have hn :
      deriv w =ᶠ[𝓝 r]
        (fun t => deriv phi t -
          D * deriv (fun s : ℝ => s ^ (-beta)) t -
          ε * deriv (fun s : ℝ => s ^ beta) t) := by
    have hnphi : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ 2 phi t :=
      (hphi r hr.1).eventually (by norm_num)
    filter_upwards [hnphi, eventually_gt_nhds hrpos] with t ht htp
    obtain ⟨hmt, _⟩ := power_derivatives (-beta) t htp
    obtain ⟨hpt, _⟩ := power_derivatives beta t htp
    change
      deriv (fun s => phi s - D * s ^ (-beta) - ε * s ^ beta) t = _
    rw [hmt.deriv, hpt.deriv]
    exact
      (((ht.differentiableAt (by norm_num)).hasDerivAt.sub
        (hmt.const_mul D)).sub (hpt.const_mul ε)).deriv
  have hww :
      HasDerivAt (deriv w)
        (deriv (deriv phi) r -
          D * ((-beta) * (-beta - 1) * r ^ (-beta - 2)) -
          ε * (beta * (beta - 1) * r ^ (beta - 2))) r :=
    ((hddphi.sub (hmm.const_mul D)).sub
      (hpp.const_mul ε)).congr_of_eventuallyEq hn
  have hz : deriv w r = 0 := hlocal.deriv_eq_zero
  have hnonpos : deriv (deriv w) r ≤ 0 :=
    second_deriv_nonpos_at_contact hwC hlocal
  have hidentity :
      deriv (deriv w) r + deriv w r / r - lam * w r / r ^ 2 =
        (deriv (deriv phi) r + deriv phi r / r -
          lam * phi r / r ^ 2) +
        (lam - beta ^ 2) * D * r ^ (-beta - 2) +
        (lam - beta ^ 2) * ε * r ^ (beta - 2) := by
    rw [hww.deriv, hw.deriv]
    dsimp [w]
    have hmE := power_euler (-beta) lam r hrpos
    have hpE := power_euler beta lam r hrpos
    calc
      deriv (deriv phi) r -
          D * ((-beta) * (-beta - 1) * r ^ (-beta - 2)) -
          ε * (beta * (beta - 1) * r ^ (beta - 2)) +
          (deriv phi r - D * ((-beta) * r ^ (-beta - 1)) -
            ε * (beta * r ^ (beta - 1))) / r -
          lam * (phi r - D * r ^ (-beta) - ε * r ^ beta) / r ^ 2
          =
          (deriv (deriv phi) r + deriv phi r / r -
            lam * phi r / r ^ 2) -
          D * ((-beta) * (-beta - 1) * r ^ (-beta - 2) +
            ((-beta) * r ^ (-beta - 1)) / r -
            lam * r ^ (-beta) / r ^ 2) -
          ε * (beta * (beta - 1) * r ^ (beta - 2) +
            (beta * r ^ (beta - 1)) / r -
            lam * r ^ beta / r ^ 2) := by ring
      _ =
          (deriv (deriv phi) r + deriv phi r / r -
            lam * phi r / r ^ 2) +
          (lam - beta ^ 2) * D * r ^ (-beta - 2) +
          (lam - beta ^ 2) * ε * r ^ (beta - 2) := by
        rw [hmE, hpE]
        ring
  have hlo := (abs_le.mp (hODE r hr1)).1
  have hpminus : 0 < r ^ (-beta - 2) :=
    Real.rpow_pos_of_pos hrpos _
  have hpplus : 0 < r ^ (beta - 2) :=
    Real.rpow_pos_of_pos hrpos _
  have hstrict :
      C * r ^ (-beta - 2) <
        (lam - beta ^ 2) * D * r ^ (-beta - 2) :=
    mul_lt_mul_of_pos_right hDC hpminus
  have hepos :
      0 < (lam - beta ^ 2) * ε * r ^ (beta - 2) :=
    mul_pos (mul_pos hgap hε) hpplus
  have hlampos : 0 < lam := by nlinarith [sq_nonneg beta]
  have hwterm : 0 < lam * w r / r ^ 2 :=
    div_pos (mul_pos hlampos hwr) (sq_pos_of_pos hrpos)
  rw [hz, zero_div, add_zero] at hidentity
  linarith

theorem subpower_euler_power_decay {phi : ℝ → ℝ} {lam beta C M : ℝ}
    (_hbeta : 0 < beta) (hlam : beta ^ 2 < lam)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hphi : ∀ r : ℝ, 1 ≤ r → ContDiffAt ℝ 2 phi r)
    (hbound1 : |phi 1| ≤ M)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ r : ℝ, R ≤ r → 1 ≤ r → |phi r| ≤ ε * r ^ beta)
    (hODE : ∀ r : ℝ, 1 < r →
      |deriv (deriv phi) r + deriv phi r / r -
        lam * phi r / r ^ 2| ≤ C * r ^ (-beta - 2)) :
    ∃ D : ℝ, 0 < D ∧
      ∀ r : ℝ, 1 ≤ r → |phi r| ≤ D * r ^ (-beta) := by
  let D : ℝ := M + C / (lam - beta ^ 2) + 1
  have hgap : 0 < lam - beta ^ 2 := sub_pos.mpr hlam
  have hquot : 0 ≤ C / (lam - beta ^ 2) :=
    div_nonneg hC hgap.le
  have hDpos : 0 < D := by
    dsimp [D]
    linarith
  have hDM : M < D := by
    dsimp [D]
    linarith
  have hDC : C < (lam - beta ^ 2) * D := by
    have hcancel :
        (lam - beta ^ 2) * (C / (lam - beta ^ 2)) = C := by
      field_simp [ne_of_gt hgap]
    have hproduct : 0 ≤ (lam - beta ^ 2) * M :=
      mul_nonneg hgap.le hM
    dsimp [D]
    nlinarith
  have hupper :=
    upper_power_bound hgap hDpos hDM hDC hphi hbound1 htail hODE
  have hnegphi :
      ∀ r : ℝ, 1 ≤ r → ContDiffAt ℝ 2 (fun t => -phi t) r := by
    intro r hr
    exact (hphi r hr).neg
  have hnegbound1 : |(fun t : ℝ => -phi t) 1| ≤ M := by
    simpa only [abs_neg] using hbound1
  have hnegtail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ r : ℝ, R ≤ r → 1 ≤ r →
        |(fun t : ℝ => -phi t) r| ≤ ε * r ^ beta := by
    intro ε hε
    obtain ⟨R, hR⟩ := htail ε hε
    refine ⟨R, ?_⟩
    intro r hr hr1
    simpa only [abs_neg] using hR r hr hr1
  have hnegODE :
      ∀ r : ℝ, 1 < r →
        |deriv (deriv (fun t => -phi t)) r +
          deriv (fun t => -phi t) r / r -
          lam * (fun t => -phi t) r / r ^ 2| ≤
          C * r ^ (-beta - 2) := by
    intro r hr
    have hd :
        deriv (fun t : ℝ => -phi t) =
          fun t => -deriv phi t := by
      funext t
      exact deriv.neg
    have hdd :
        deriv (fun t : ℝ => -deriv phi t) =
          fun t => -deriv (deriv phi) t := by
      funext t
      exact deriv.neg
    rw [hd, hdd]
    have heq :
        -deriv (deriv phi) r + -deriv phi r / r -
          lam * -phi r / r ^ 2 =
          -(deriv (deriv phi) r + deriv phi r / r -
            lam * phi r / r ^ 2) := by
      ring
    rw [heq, abs_neg]
    exact hODE r hr
  have hlower :=
    upper_power_bound hgap hDpos hDM hDC
      hnegphi hnegbound1 hnegtail hnegODE
  refine ⟨D, hDpos, ?_⟩
  intro r hr
  exact abs_le.mpr ⟨by linarith [hlower r hr], hupper r hr⟩

end PlanarArxiv.LogInverse
