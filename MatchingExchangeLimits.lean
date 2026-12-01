import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower.MatchingExchange

private theorem second_order_limit
    (f g h : ℝ → ℝ)
    (hfg : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (g x) x)
    (hgh : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt g (h x) x)
    (hh : ContinuousAt h 0) :
    Tendsto (fun x => (f x - f 0 - g 0 * x) / x ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (h 0 / 2)) := by
  have hf0 := hfg.self_of_nhds
  have hg0 := hgh.self_of_nhds
  have hx : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x :=
    self_mem_nhdsWithin
  have hfg' : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt f (g x) x :=
    hfg.filter_mono nhdsWithin_le_nhds
  have hgh' : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt g (h x) x :=
    hgh.filter_mono nhdsWithin_le_nhds
  have hfirst :
      Tendsto (fun x => (g x - g 0) / (2 * x))
        (𝓝[>] (0 : ℝ)) (𝓝 (h 0 / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT
      (g := fun x : ℝ => 2 * x)
      (g' := fun _ : ℝ => 2)
      (hgh'.mono fun x hd => hd.sub_const (g 0))
      (Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun _ => by norm_num)
      ?_ ?_ ?_
    · convert! (hasDerivAt_id x).const_mul 2 using 1;
        first
        | rfl
        | norm_num
    · have hc : Tendsto (fun _ : ℝ => g 0) (𝓝 (0 : ℝ)) (𝓝 (g 0)) :=
        tendsto_const_nhds
      simpa only [sub_self] using
        (hg0.continuousAt.tendsto.sub hc).mono_left nhdsWithin_le_nhds
    · have hid : Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 0) :=
        tendsto_id
      have hc : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 2) :=
        tendsto_const_nhds
      simpa only [mul_zero] using
        (hc.mul hid).mono_left nhdsWithin_le_nhds
    · exact (hh.tendsto.div_const 2).mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsGT
    (g := fun x : ℝ => x ^ 2)
    (g' := fun x : ℝ => 2 * x)
    (hfg'.mono fun x hd => ?_)
    (Filter.Eventually.of_forall fun x => ?_)
    (hx.mono fun x hxp => by positivity)
    ?_ ?_ hfirst
  · convert! (hd.sub_const (f 0)).sub
      ((hasDerivAt_id x).const_mul (g 0)) using 1;
      first
      | rfl
      | ring
  · convert! (hasDerivAt_id x).pow 2 using 1;
      first
      | rfl
      | (simp only [id_eq]; ring)
  · have hfc : Tendsto (fun _ : ℝ => f 0) (𝓝 (0 : ℝ)) (𝓝 (f 0)) :=
      tendsto_const_nhds
    have hgc : Tendsto (fun _ : ℝ => g 0) (𝓝 (0 : ℝ)) (𝓝 (g 0)) :=
      tendsto_const_nhds
    have hid : Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 0) :=
      tendsto_id
    simpa only [sub_self, mul_zero] using
      ((hf0.continuousAt.tendsto.sub hfc).sub
        (hgc.mul hid)).mono_left nhdsWithin_le_nhds
  · have hid : Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 0) :=
      tendsto_id
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (hid.pow 2).mono_left nhdsWithin_le_nhds

theorem exchange_parameter_limits {κ : ℝ} (hκ : 0 < κ) (s t : ℝ) :
    let C := fun p : ℝ => 1 + (s + t / p) / (κ * p)
    let D := fun p : ℝ => (C p) ^ ((κ * p + 1) / (p + 1))
    let τ := fun p : ℝ => (C p) ^ (-(κ * p * p - 1) / (2 * (p + 1)))
    Tendsto C atTop (𝓝 1) ∧ Tendsto D atTop (𝓝 1) ∧
    Tendsto (fun p : ℝ => -Real.log (τ p)) atTop (𝓝 (s / 2)) ∧
    Tendsto (fun p : ℝ => κ * p * (p * ((D p)⁻¹ - 1) + s)) atTop
      (𝓝 (-κ * t + (κ - 1) * s + (κ + 1) * s ^ 2 / 2)) := by
  dsimp only
  have hk : κ ≠ 0 := ne_of_gt hκ
  let a : ℝ → ℝ := fun x => 1 + (s + t * x) * x / κ
  let a₁ : ℝ → ℝ := fun x => (s + 2 * t * x) / κ
  let a₂ : ℝ := 2 * t / κ
  let b : ℝ → ℝ := fun x => (κ + x) / (1 + x)
  let b₁ : ℝ → ℝ := fun x => (1 - κ) / (1 + x) ^ 2
  let b₂ : ℝ → ℝ := fun x => -2 * (1 - κ) / (1 + x) ^ 3
  let u : ℝ → ℝ := fun x => -(b x * Real.log (a x))
  let v : ℝ → ℝ := fun x =>
    -(b₁ x * Real.log (a x) + b x * (a₁ x / a x))
  let w : ℝ → ℝ := fun x =>
    -(b₂ x * Real.log (a x) +
      2 * b₁ x * (a₁ x / a x) +
      b x * ((a₂ * a x - a₁ x * a₁ x) / (a x) ^ 2))
  let f : ℝ → ℝ := fun x => Real.exp (u x)
  let g : ℝ → ℝ := fun x => Real.exp (u x) * v x
  let h : ℝ → ℝ := fun x => Real.exp (u x) * ((v x) ^ 2 + w x)
  have ha0 : a 0 = 1 := by simp [a]
  have hb0 : b 0 = κ := by simp [b]
  have hu0 : u 0 = 0 := by simp [u, ha0]
  have hf0 : f 0 = 1 := by simp [f, hu0]
  have hv0 : v 0 = -s := by
    dsimp [v]
    rw [ha0, hb0]
    simp [a₁]
    field_simp
  have hg0 : g 0 = -s := by simp [g, hu0, hv0]
  have ha : ∀ x : ℝ, HasDerivAt a (a₁ x) x := by
    intro x
    convert!
      ((((hasDerivAt_id x).const_mul t).const_add s).mul
        (hasDerivAt_id x)).div_const κ |>.const_add 1 using 1;
      first
      | rfl
      | (simp only [a₁, id_eq]; ring)
  have ha₁ : ∀ x : ℝ, HasDerivAt a₁ a₂ x := by
    intro x
    convert! (((hasDerivAt_id x).const_mul (2 * t)).const_add s).div_const κ
      using 1;
      first
      | rfl
      | (simp only [a₂]; ring)
  have hb : ∀ x : ℝ, 1 + x ≠ 0 → HasDerivAt b (b₁ x) x := by
    intro x hx
    convert! ((hasDerivAt_id x).const_add κ).div
      ((hasDerivAt_id x).const_add 1) hx using 1;
      first
      | rfl
      | (simp only [b₁, id_eq]; ring)
  have hb₁ : ∀ x : ℝ, 1 + x ≠ 0 → HasDerivAt b₁ (b₂ x) x := by
    intro x hx
    convert! (hasDerivAt_const x (1 - κ)).div
      (((hasDerivAt_id x).const_add 1).pow 2) (pow_ne_zero 2 hx)
      using 1
    change -2 * (1 - κ) / (1 + x) ^ 3 =
      (0 * (1 + x) ^ 2 - (1 - κ) * (2 * (1 + x) ^ (2 - 1) * 1)) /
        ((1 + x) ^ 2) ^ 2
    field_simp [hx]
    ring
  have hu : ∀ x : ℝ, 1 + x ≠ 0 → a x ≠ 0 →
      HasDerivAt u (v x) x := by
    intro x hx hax
    exact ((hb x hx).mul ((ha x).log hax)).neg
  have hv : ∀ x : ℝ, 1 + x ≠ 0 → a x ≠ 0 →
      HasDerivAt v (w x) x := by
    intro x hx hax
    convert!
      (((hb₁ x hx).mul ((ha x).log hax)).add
        ((hb x hx).mul ((ha₁ x).div (ha x) hax))).neg using 1;
      first
      | rfl
      | (simp only [w, Pi.div_apply]; ring)
  have hac : ContinuousAt a 0 := (ha 0).continuousAt
  have hbc : ContinuousAt b 0 := (hb 0 (by norm_num)).continuousAt
  have hap : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < a x := by
    apply hac.eventually
    exact isOpen_Ioi.mem_nhds
      (show a 0 ∈ Ioi (0 : ℝ) by simp only [mem_Ioi, ha0, zero_lt_one])
  have hden : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), 1 + x ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hfg : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (g x) x := by
    filter_upwards [hap, hden] with x hx hd
    exact (hu x hd (ne_of_gt hx)).exp
  have hgh : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt g (h x) x := by
    filter_upwards [hap, hden] with x hx hd
    convert! ((hu x hd (ne_of_gt hx)).exp).mul
      (hv x hd (ne_of_gt hx)) using 1;
      first
      | rfl
      | (dsimp only [h]; ring)
  have hh : ContinuousAt h 0 := by
    have ha₁c : ContinuousAt a₁ 0 := (ha₁ 0).continuousAt
    have hlogc : ContinuousAt (fun x => Real.log (a x)) 0 :=
      hac.log (by simp only [ha0, ne_eq, one_ne_zero, not_false_eq_true])
    have hb₁c : ContinuousAt b₁ 0 :=
      continuousAt_const.div
        ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)
    have hb₂c : ContinuousAt b₂ 0 :=
      continuousAt_const.div
        ((continuousAt_const.add continuousAt_id).pow 3) (by norm_num)
    have hquot : ContinuousAt (fun x => a₁ x / a x) 0 :=
      ha₁c.div hac (by rw [ha0]; norm_num)
    have hquot₂ :
        ContinuousAt
          (fun x => (a₂ * a x - a₁ x * a₁ x) / (a x) ^ 2) 0 :=
      ((continuousAt_const.mul hac).sub (ha₁c.mul ha₁c)).div
        (hac.pow 2) (by rw [ha0]; norm_num)
    have hvc : ContinuousAt v 0 :=
      ((hb₁c.mul hlogc).add (hbc.mul hquot)).neg
    have hwc : ContinuousAt w 0 :=
      (((hb₂c.mul hlogc).add
        ((continuousAt_const.mul hb₁c).mul hquot)).add
          (hbc.mul hquot₂)).neg
    have hc :=
      (Real.continuous_exp.continuousAt.comp (hbc.mul hlogc).neg).mul
        ((hvc.pow 2).add hwc)
    change ContinuousAt
      (fun x => Real.exp (-(b x * Real.log (a x))) * (v x ^ 2 + w x)) 0 at hc
    exact hc
  have hsecond := second_order_limit f g h hfg hgh hh
  have hhval :
      κ * (h 0 / 2) =
        -κ * t + (κ - 1) * s + (κ + 1) * s ^ 2 / 2 := by
    dsimp [h]
    rw [hu0, hv0]
    simp only [Real.exp_zero, one_mul]
    dsimp [w]
    rw [ha0, hb0]
    simp only [Real.log_one, mul_zero, zero_add, one_pow, div_one]
    dsimp [b₁, a₁, a₂]
    simp only [add_zero, mul_zero, one_pow, div_one]
    field_simp [hk]
    ring
  have hscaled :
      Tendsto (fun x => κ * ((f x - 1 + s * x) / x ^ 2))
        (𝓝[>] (0 : ℝ))
        (𝓝 (-κ * t + (κ - 1) * s + (κ + 1) * s ^ 2 / 2)) := by
    have hc :
        Tendsto (fun _ : ℝ => κ) (𝓝[>] (0 : ℝ)) (𝓝 κ) :=
      tendsto_const_nhds
    have hs := hc.mul hsecond
    rw [hhval] at hs
    simpa only [hf0, hg0, neg_mul, sub_neg_eq_add] using hs
  have hlog :
      Tendsto (fun x => Real.log (a x) / x)
        (𝓝[>] (0 : ℝ)) (𝓝 (s / κ)) := by
    have hld : HasDerivAt (fun x => Real.log (a x)) (s / κ) 0 := by
      convert! (ha 0).log (by simp only [ha0, ne_eq, one_ne_zero,
        not_false_eq_true]) using 1; simp [a₁, ha0]
    refine HasDerivAt.lhopital_zero_nhdsGT
      (f' := fun x : ℝ => a₁ x / a x)
      (g := fun x : ℝ => x)
      (g' := fun _ : ℝ => 1)
      ?_ (Filter.Eventually.of_forall hasDerivAt_id)
      (Filter.Eventually.of_forall fun _ => one_ne_zero)
      ?_ ?_ ?_
    · filter_upwards [hap.filter_mono nhdsWithin_le_nhds] with x hx
      exact (ha x).log (ne_of_gt hx)
    · simpa only [ha0, Real.log_one] using
        hld.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact (show Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 0) from
        tendsto_id).mono_left nhdsWithin_le_nhds
    · have hc : ContinuousAt (fun x => a₁ x / a x) 0 :=
        (ha₁ 0).continuousAt.div hac (by rw [ha0]; norm_num)
      simpa [a₁, ha0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hi : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hp : ∀ᶠ p : ℝ in atTop, 0 < p := eventually_gt_atTop 0
  have hiGT : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hi, hp.mono fun p hpp => inv_pos.mpr hpp⟩
  have hapos : ∀ᶠ p : ℝ in atTop, 0 < a (p⁻¹) := hi.eventually hap
  have hCeq : ∀ p : ℝ, p ≠ 0 →
      1 + (s + t / p) / (κ * p) = a (p⁻¹) := by
    intro p hpn
    dsimp [a]
    field_simp
  have hC :
      Tendsto (fun p : ℝ => 1 + (s + t / p) / (κ * p))
        atTop (𝓝 1) := by
    have hc : Tendsto (fun p : ℝ => a (p⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, ha0] using hac.tendsto.comp hi
    apply hc.congr'
    filter_upwards [hp] with p hpp
    exact (hCeq p (ne_of_gt hpp)).symm
  have hDexp : ∀ᶠ p : ℝ in atTop,
      (1 + (s + t / p) / (κ * p)) ^ ((κ * p + 1) / (p + 1)) =
        Real.exp (-u (p⁻¹)) := by
    filter_upwards [hp, hapos] with p hpp hap'
    have hpn : p ≠ 0 := ne_of_gt hpp
    have hp1 : p + 1 ≠ 0 := by linarith
    rw [hCeq p hpn, Real.rpow_def_of_pos hap']
    congr 1
    dsimp [u, b]
    field_simp
  have huc : ContinuousAt u 0 :=
    (hu 0 (by norm_num) (by rw [ha0]; norm_num)).continuousAt
  have hD :
      Tendsto
        (fun p : ℝ =>
          (1 + (s + t / p) / (κ * p)) ^ ((κ * p + 1) / (p + 1)))
        atTop (𝓝 1) := by
    have he := Real.continuous_exp.continuousAt.tendsto.comp
      (huc.tendsto.neg.comp hi)
    have he' : Tendsto (fun p : ℝ => Real.exp (-u (p⁻¹))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, hu0, neg_zero, Real.exp_zero] using he
    exact he'.congr' (Filter.EventuallyEq.symm hDexp)
  have hcoef :
      Tendsto (fun x : ℝ => (κ - x ^ 2) / (2 * (1 + x)))
        (𝓝[>] (0 : ℝ)) (𝓝 (κ / 2)) := by
    have hc : ContinuousAt (fun x : ℝ => (κ - x ^ 2) / (2 * (1 + x))) 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).div
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
        (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htauaux := (hcoef.mul hlog).comp hiGT
  have htau :
      Tendsto
        (fun p : ℝ =>
          -Real.log ((1 + (s + t / p) / (κ * p)) ^
            (-(κ * p * p - 1) / (2 * (p + 1)))))
        atTop (𝓝 (s / 2)) := by
    have hvalue : κ / 2 * (s / κ) = s / 2 := by field_simp
    rw [hvalue] at htauaux
    apply htauaux.congr'
    filter_upwards [hp, hapos] with p hpp hap'
    have hpn : p ≠ 0 := ne_of_gt hpp
    have hp1 : p + 1 ≠ 0 := by linarith
    simp only [Function.comp_apply]
    rw [hCeq p hpn, Real.log_rpow hap']
    field_simp
  have hfinal := hscaled.comp hiGT
  have hfinal' :
      Tendsto
        (fun p : ℝ =>
          κ * p *
            (p *
                (((1 + (s + t / p) / (κ * p)) ^
                    ((κ * p + 1) / (p + 1)))⁻¹ - 1) +
              s))
        atTop
        (𝓝 (-κ * t + (κ - 1) * s + (κ + 1) * s ^ 2 / 2)) := by
    apply hfinal.congr'
    filter_upwards [hp, hDexp] with p hpp hde
    have hpn : p ≠ 0 := ne_of_gt hpp
    simp only [Function.comp_apply]
    rw [hde]
    have hef : (Real.exp (-u (p⁻¹)))⁻¹ = f (p⁻¹) := by
      simp [f, ← Real.exp_neg]
    rw [hef]
    field_simp
  exact ⟨hC, hD, htau, hfinal'⟩

end RadialPower.MatchingExchange
