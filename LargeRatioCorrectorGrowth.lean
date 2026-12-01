import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem coupled_volterra_polynomial_growth
    {T A B : ℝ} (hT : 0 ≤ T) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    {X Y w : ℝ → ℝ}
    (hXc : ContinuousOn X (Ici T)) (hYc : ContinuousOn Y (Ici T))
    (hwc : ContinuousOn w (Ici T)) (hwn : ∀s ∈ Ici T, 0 ≤ w s)
    (hwi : IntegrableOn (fun s => w s * (1+s)^4) (Ici T))
    (hsmall : B^2 * (∫s in Ici T, w s * (1+s)^4) ≤ 1/2)
    (hX : ∀t ∈ Ici T, |X t| ≤ A*(1+t)^4 +
      B*(∫s in Icc T t, (t-s)*|Y s|))
    (hY : ∀t ∈ Ici T, |Y t| ≤ A*(1+t) +
      B*(∫s in Icc T t, (t-s)*w s*|X s|)) :
    ∀t ∈ Ici T,
      |X t| ≤ (2*A*(1+B))*(1+t)^4 ∧
      |Y t| ≤ (A+2*A*B*(1+B)*(∫s in Ici T,w s*(1+s)^4))*(1+t) := by
  have hp : ∀ s ∈ Ici T, 0 < 1 + s := by
    intro s hs
    have : T ≤ s := hs
    linarith
  have hpc : Continuous (fun s : ℝ => 1 + s) :=
    continuous_const.add continuous_id
  let f : ℝ → ℝ := fun s => w s * (1 + s)^4
  let J : ℝ := ∫ s in Ici T, f s
  have hfn : ∀ s ∈ Ici T, 0 ≤ f s := by
    intro s hs
    exact mul_nonneg (hwn s hs) (by positivity)
  have hfnae : 0 ≤ᵐ[volume.restrict (Ici T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact hfn s hs
  have hJ : 0 ≤ J := integral_nonneg_of_ae hfnae
  have hfi : IntegrableOn f (Ici T) := hwi
  have hsmall' : B^2 * J ≤ 1 / 2 := hsmall
  intro L hL
  have hTL : T ≤ L := hL
  have hsub : Icc T L ⊆ Ici T := fun s hs => hs.1
  have hXratio : ContinuousOn (fun s => |X s| / (1 + s)^4) (Icc T L) := by
    apply (hXc.mono hsub).abs.div (hpc.pow 4).continuousOn
    intro s hs
    exact ne_of_gt (pow_pos (hp s (hsub hs)) 4)
  have hYratio : ContinuousOn (fun s => |Y s| / (1 + s)) (Icc T L) := by
    apply (hYc.mono hsub).abs.div hpc.continuousOn
    intro s hs
    exact ne_of_gt (hp s (hsub hs))
  obtain ⟨x, hx, hxmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hTL) hXratio
  obtain ⟨y, hy, hymax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hTL) hYratio
  let NX : ℝ := |X x| / (1 + x)^4
  let NY : ℝ := |Y y| / (1 + y)
  have hNX : 0 ≤ NX := div_nonneg (abs_nonneg _) (by positivity)
  have hNY : 0 ≤ NY :=
    div_nonneg (abs_nonneg _) (le_of_lt (hp y (hsub hy)))
  have hboundX : ∀ s ∈ Icc T L, |X s| ≤ NX * (1 + s)^4 := by
    intro s hs
    apply (div_le_iff₀ (pow_pos (hp s (hsub hs)) 4)).mp
    change |X s| / (1 + s)^4 ≤ |X x| / (1 + x)^4
    exact hxmax hs
  have hboundY : ∀ s ∈ Icc T L, |Y s| ≤ NY * (1 + s) := by
    intro s hs
    apply (div_le_iff₀ (hp s (hsub hs))).mp
    change |Y s| / (1 + s) ≤ |Y y| / (1 + y)
    exact hymax hs
  have hJinterval : ∀ t ∈ Icc T L, (∫ s in Icc T t, f s) ≤ J := by
    intro t ht
    have hs : Icc T t ⊆ Ici T := fun s hs => hs.1
    have hsae : ∀ᵐ s ∂volume, s ∈ Icc T t → s ∈ Ici T :=
      Filter.Eventually.of_forall (fun s hs' => hs hs')
    change (∫ s in Icc T t, f s) ≤ ∫ s in Ici T, f s
    exact setIntegral_mono_set hfi hfnae hsae
  have hIX : ∀ t ∈ Icc T L,
      (∫ s in Icc T t, (t - s) * |Y s|) ≤ NY * (1 + t)^4 := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hT ht.1
    have hpt : 0 ≤ 1 + t := le_of_lt (hp t (hsub ht))
    have hst : Icc T t ⊆ Icc T L := by
      intro s hs
      exact ⟨hs.1, le_trans hs.2 ht.2⟩
    have hcont : ContinuousOn (fun s => (t - s) * |Y s|) (Icc T t) :=
      (continuous_const.sub continuous_id).continuousOn.mul
        (hYc.mono (fun s hs => hs.1)).abs
    have hint : IntegrableOn (fun s => (t - s) * |Y s|) (Icc T t) :=
      hcont.integrableOn_Icc
    have hconst : IntegrableOn (fun _ : ℝ => NY * (1 + t)^2) (Icc T t) :=
      continuous_const.continuousOn.integrableOn_Icc
    have hmono :
        (∫ s in Icc T t, (t - s) * |Y s|) ≤
          ∫ _s in Icc T t, NY * (1 + t)^2 := by
      apply integral_mono_ae hint hconst
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs0 : 0 ≤ s := le_trans hT hs.1
      have hts : t - s ≤ 1 + t := by linarith
      calc
        (t - s) * |Y s| ≤ (1 + t) * (NY * (1 + s)) :=
          mul_le_mul hts (hboundY s (hst hs)) (abs_nonneg _) hpt
        _ ≤ (1 + t) * (NY * (1 + t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (show 1+s<=1+t by linarith [hs.2]) hNY)
            hpt
        _ = NY * (1 + t)^2 := by ring
    have hconstval :
        (∫ _s in Icc T t, NY * (1 + t)^2) =
          (t - T) * (NY * (1 + t)^2) := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1),
        smul_eq_mul]
    have hp34 : (1 + t)^3 ≤ (1 + t)^4 := by
      have hh := mul_nonneg ht0 (show 0 ≤ (1 + t)^3 by positivity)
      nlinarith
    calc
      (∫ s in Icc T t, (t - s) * |Y s|)
          ≤ (t - T) * (NY * (1 + t)^2) := hmono.trans_eq hconstval
      _ ≤ (1 + t) * (NY * (1 + t)^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = NY * (1 + t)^3 := by ring
      _ ≤ NY * (1 + t)^4 := mul_le_mul_of_nonneg_left hp34 hNY
  have hIY : ∀ t ∈ Icc T L,
      (∫ s in Icc T t, (t - s) * w s * |X s|) ≤ NX * (1 + t) * J := by
    intro t ht
    have hpt : 0 ≤ 1 + t := le_of_lt (hp t (hsub ht))
    have hst : Icc T t ⊆ Icc T L := by
      intro s hs
      exact ⟨hs.1, le_trans hs.2 ht.2⟩
    have hsT : Icc T t ⊆ Ici T := fun s hs => hs.1
    have hcont :
        ContinuousOn (fun s => (t - s) * w s * |X s|) (Icc T t) :=
      ((continuous_const.sub continuous_id).continuousOn.mul
        (hwc.mono hsT)).mul (hXc.mono hsT).abs
    have hint :
        IntegrableOn (fun s => (t - s) * w s * |X s|) (Icc T t) :=
      hcont.integrableOn_Icc
    have hfit : IntegrableOn f (Icc T t) := hfi.mono_set hsT
    have hmono :
        (∫ s in Icc T t, (t - s) * w s * |X s|) ≤
          ∫ s in Icc T t, (NX * (1 + t)) * f s := by
      apply integral_mono_ae hint (hfit.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hws : 0 ≤ w s := hwn s (hsT hs)
      have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hs0 : 0 ≤ s := le_trans hT hs.1
      calc
        (t - s) * w s * |X s|
            ≤ (t - s) * w s * (NX * (1 + s)^4) :=
          mul_le_mul_of_nonneg_left (hboundX s (hst hs)) (mul_nonneg hts0 hws)
        _ ≤ (1 + t) * w s * (NX * (1 + s)^4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith : t - s ≤ 1 + t) hws)
            (mul_nonneg hNX (by positivity))
        _ = (NX * (1 + t)) * f s := by dsimp [f]; ring
    calc
      (∫ s in Icc T t, (t - s) * w s * |X s|)
          ≤ ∫ s in Icc T t, (NX * (1 + t)) * f s := hmono
      _ = (NX * (1 + t)) * ∫ s in Icc T t, f s := by
        rw [integral_const_mul]
      _ ≤ (NX * (1 + t)) * J :=
        mul_le_mul_of_nonneg_left (hJinterval t ht) (mul_nonneg hNX hpt)
      _ = NX * (1 + t) * J := rfl
  have hxval : |X x| = NX * (1 + x)^4 := by
    dsimp [NX]
    exact (div_mul_cancel₀ _ (ne_of_gt (pow_pos (hp x (hsub hx)) 4))).symm
  have hyval : |Y y| = NY * (1 + y) := by
    dsimp [NY]
    exact (div_mul_cancel₀ _ (ne_of_gt (hp y (hsub hy)))).symm
  have hNXineq : NX ≤ A + B * NY := by
    apply (mul_le_mul_iff_left₀ (pow_pos (hp x (hsub hx)) 4)).mp
    have hh := hX x (hsub hx)
    have hi := mul_le_mul_of_nonneg_left (hIX x hx) hB
    rw [hxval] at hh
    nlinarith
  have hNYineq : NY ≤ A + B * J * NX := by
    apply (mul_le_mul_iff_left₀ (hp y (hsub hy))).mp
    have hh := hY y (hsub hy)
    have hi := mul_le_mul_of_nonneg_left (hIY y hy) hB
    rw [hyval] at hh
    nlinarith
  have habsorb : NX ≤ A * (1 + B) + (B^2 * J) * NX := by
    have hh := mul_le_mul_of_nonneg_left hNYineq hB
    nlinarith [hNXineq]
  have hNXfinal : NX ≤ 2 * A * (1 + B) := by
    have hh := mul_le_mul_of_nonneg_right hsmall' hNX
    nlinarith [habsorb]
  have hNYfinal : NY ≤ A + 2 * A * B * (1 + B) * J := by
    have hh :=
      mul_le_mul_of_nonneg_left hNXfinal (mul_nonneg hB hJ)
    nlinarith [hNYineq]
  have hLL : L ∈ Icc T L := ⟨hTL, le_rfl⟩
  constructor
  · exact (hboundX L hLL).trans
      (mul_le_mul_of_nonneg_right hNXfinal (by positivity))
  · change |Y L| ≤ (A + 2 * A * B * (1 + B) * J) * (1 + L)
    exact (hboundY L hLL).trans
      (mul_le_mul_of_nonneg_right hNYfinal (le_of_lt (hp L hL)))

end RadialShooting.LargeRatioCorrector
