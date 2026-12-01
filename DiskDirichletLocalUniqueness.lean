import DiskDirichletLocalEquation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section
namespace DiskRadialFamily

theorem LocalEquation.restrict {R r : ℝ} {w dw f : ℝ → ℝ}
    (h : LocalEquation R w dw f) (hr : r ≤ R) : LocalEquation r w dw f :=
  ⟨h.continuous.mono (fun _ ht => ⟨ht.1,ht.2.trans hr⟩),
   h.continuous_slope.mono (fun _ ht => ⟨ht.1,ht.2.trans hr⟩),
   h.continuous_source.mono (fun _ ht => ⟨ht.1,ht.2.trans hr⟩),
   fun t ht => h.derivative t ⟨ht.1,ht.2.trans hr⟩,
   fun t ht => h.equation t ⟨ht.1,ht.2.trans_le hr⟩⟩

theorem localEquation_of_classical {R : ℝ} {w f : ℝ → ℝ}
    (hs : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 2 w r) (hf : ContinuousOn f (Icc 0 R))
    (hode : ∀ r ∈ Ioo 0 R, deriv (deriv w) r+deriv w r/r=f r) :
    LocalEquation R w (deriv w) f where
  continuous := fun r hr => (hs r hr).continuousAt.continuousWithinAt
  continuous_slope := fun r hr =>
    ((hs r hr).derivWithin (by norm_num : (0:ℕ∞ω)+1 ≤ 2)).continuousAt.continuousWithinAt
  continuous_source := hf
  derivative := fun r hr => ((hs r hr).differentiableAt (by norm_num)).hasDerivAt
  equation := by
    intro r hr
    have hd := (((hs r ⟨hr.1.le,hr.2.le⟩).derivWithin
      (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by norm_num)).hasDerivAt
    convert! hd using 1
    linarith [hode r hr]

/-- Local uniqueness of the actual positive-part ODE. Compactness supplies
all Lipschitz bounds internally; no global extension of the nonlinear system is required. -/
theorem local_power_uniqueness {p q R : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 0 ≤ R)
    {u₁ v₁ du₁ dv₁ u₂ v₂ du₂ dv₂ : ℝ → ℝ}
    (hu₁ : LocalEquation R u₁ du₁ (fun r => -positivePower p (v₁ r)))
    (hv₁ : LocalEquation R v₁ dv₁ (fun r => -positivePower q (u₁ r)))
    (hu₂ : LocalEquation R u₂ du₂ (fun r => -positivePower p (v₂ r)))
    (hv₂ : LocalEquation R v₂ dv₂ (fun r => -positivePower q (u₂ r)))
    (hU0 : u₁ 0=u₂ 0) (hV0 : v₁ 0=v₂ 0) :
    ∀ r ∈ Icc 0 R, u₁ r=u₂ r ∧ v₁ r=v₂ r := by
  have hne : (Icc (0:ℝ) R).Nonempty := ⟨0,le_rfl,hR⟩
  obtain ⟨a,ha,hmaxa⟩ := isCompact_Icc.exists_isMaxOn hne hu₁.continuous
  obtain ⟨b,hb,hmaxb⟩ := isCompact_Icc.exists_isMaxOn hne hu₂.continuous
  obtain ⟨c,hc,hmaxc⟩ := isCompact_Icc.exists_isMaxOn hne hv₁.continuous
  obtain ⟨d,hd,hmaxd⟩ := isCompact_Icc.exists_isMaxOn hne hv₂.continuous
  let A := max (u₁ a) (u₂ b)
  let B := max (v₁ c) (v₂ d)
  let C := sourceLipschitzConstant p B hp+sourceLipschitzConstant q A hq
  have hC : 0 ≤ C := add_nonneg (sourceLipschitzConstant_spec p B hp).1
    (sourceLipschitzConstant_spec q A hq).1
  have hbound : ∀ t ∈ Icc 0 R,
      |(-positivePower p (v₁ t))-(-positivePower p (v₂ t))|+
      |(-positivePower q (u₁ t))-(-positivePower q (u₂ t))| ≤
        C*(|u₁ t-u₂ t|+|v₁ t-v₂ t|)+0 := by
    intro t ht
    have hu := (sourceLipschitzConstant_spec q A hq).2
      (u₁ t) ((hmaxa ht).trans (le_max_left _ _))
      (u₂ t) ((hmaxb ht).trans (le_max_right _ _))
    have hv := (sourceLipschitzConstant_spec p B hp).2
      (v₁ t) ((hmaxc ht).trans (le_max_left _ _))
      (v₂ t) ((hmaxd ht).trans (le_max_right _ _))
    simp only [neg_sub_neg,abs_sub_comm (positivePower p (v₂ t)),
      abs_sub_comm (positivePower q (u₂ t))]
    dsimp [C]
    nlinarith [mul_nonneg (sourceLipschitzConstant_spec p B hp).1 (abs_nonneg (u₁ t-u₂ t)),
      mul_nonneg (sourceLipschitzConstant_spec q A hq).1 (abs_nonneg (v₁ t-v₂ t))]
  intro r hr
  have hh := local_pair_bound ((hu₁.sub hu₂).restrict hr.2) ((hv₁.sub hv₂).restrict hr.2)
    hr.1 hC (show (0:ℝ)≤0 from le_rfl) (fun t ht => hbound t ⟨ht.1,ht.2.trans hr.2⟩)
  simp only [hU0,hV0,sub_self,abs_zero,add_zero,mul_zero,zero_mul] at hh
  have hU : |u₁ r-u₂ r|=0 := by linarith [abs_nonneg (u₁ r-u₂ r),abs_nonneg (v₁ r-v₂ r)]
  have hV : |v₁ r-v₂ r|=0 := by linarith [abs_nonneg (u₁ r-u₂ r),abs_nonneg (v₁ r-v₂ r)]
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hU),sub_eq_zero.mp (abs_eq_zero.mp hV)⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.localEquation_of_classical
#print axioms DiskRadialFamily.local_power_uniqueness

