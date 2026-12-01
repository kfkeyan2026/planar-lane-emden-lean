import MatchingShiftedCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace PlanarMatching.Shifted
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_expansion_smallness {F : ℝ → E} {f₀ f₁ g : E} {ρ t T B C : ℝ}
    (hρ : ρ∈Icc 0 1) (hT : 0≤T) (_hB : 0≤B) (hC : 0≤C) (ht : |t|≤T)
    (h₁ : ‖f₁‖≤B) (hg : ‖g‖≤B)
    (hc : ContDiffAt ℝ 1 (fun t=>F t-f₀-ρ • (t • f₁+g)) t)
    (he : ‖F t-f₀-ρ • (t • f₁+g)‖+
      ‖deriv (fun t=>F t-f₀-ρ • (t • f₁+g)) t‖≤C*ρ^2) :
    ContDiffAt ℝ 1 F t ∧
      ‖F t-f₀‖+‖deriv F t‖≤(C+B*(T+2))*ρ := by
  let e := fun t=>F t-f₀-ρ • (t • f₁+g)
  have hid : F=fun x=>f₀+ρ • (x • f₁+g)+e x := by funext x; dsimp [e]; abel
  have hp : ContDiffAt ℝ 1 (fun x : ℝ=>f₀+ρ • (x • f₁+g)) t :=
    contDiffAt_const.add (((contDiffAt_id.smul contDiffAt_const).add contDiffAt_const).const_smul ρ)
  have hf : ContDiffAt ℝ 1 F t := by rw [hid]; exact hp.add hc
  have hd : deriv F t=ρ • f₁+deriv e t := by
    have hpp := ((((hasDerivAt_id t).smul_const f₁).add_const g).const_smul ρ).const_add f₀
    have hh := hpp.add (hc.differentiableAt (by norm_num)).hasDerivAt
    rw [hid]
    convert! hh.deriv using 1
    simp only [e,one_smul]
  refine ⟨hf,?_⟩
  have hv : ‖F t-f₀‖≤ρ*(|t| *‖f₁‖+‖g‖)+‖e t‖ := by
    have heq : F t-f₀=ρ • (t • f₁+g)+e t := by dsimp [e]; abel
    rw [heq]
    have hh := norm_add_le (ρ • (t • f₁+g)) (e t)
    rw [norm_smul,Real.norm_of_nonneg hρ.1] at hh
    have hh₂ := norm_add_le (t • f₁) g
    rw [norm_smul,Real.norm_eq_abs] at hh₂
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hh₂ hρ.1) le_rfl)
  have hdv : ‖deriv F t‖≤ρ*‖f₁‖+‖deriv e t‖ := by
    rw [hd]
    simpa only [norm_smul,Real.norm_of_nonneg hρ.1] using norm_add_le (ρ • f₁) (deriv e t)
  have htf : |t| *‖f₁‖≤T*B := mul_le_mul ht h₁ (norm_nonneg _) hT
  have hbase : ρ*(|t| *‖f₁‖+‖g‖)+ρ*‖f₁‖≤ρ*(T*B+B+B) := by
    nlinarith [mul_le_mul_of_nonneg_left htf hρ.1,
      mul_le_mul_of_nonneg_left h₁ hρ.1,mul_le_mul_of_nonneg_left hg hρ.1]
  have hsq : C*ρ^2≤C*ρ := mul_le_mul_of_nonneg_left (by nlinarith [hρ.1,hρ.2]) hC
  change ‖e t‖+‖deriv e t‖≤C*ρ^2 at he
  nlinarith

end PlanarMatching.Shifted

namespace RadialPower.Matching

theorem entire_corrector_coefficient_compact_bounds {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) :
    ∃ B : ℝ,0<B ∧ ∀ κ∈Icc k₀ k₁,∀ s∈Icc l u,
      ‖entireCoefficientMap globalSolution s‖≤B ∧
      ‖deriv (entireCoefficientMap globalSolution) s‖≤B ∧
      ‖correctorMomentFamily globalSolution κ s‖≤B := by
  have hc : ContinuousOn (fun s=>‖entireCoefficientMap globalSolution s‖+
      ‖deriv (entireCoefficientMap globalSolution) s‖) (Icc l u) := by
    intro s hs
    have hh := entireCoefficientMap_contDiffAt globalSolution (hJ.finite hs) 1
    exact (hh.continuousAt.norm.add
      (hh.derivWithin (m := 0) (by norm_num)).continuousAt.norm).continuousWithinAt
  obtain ⟨Bf,hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨Bg,hBg,hgg⟩ := correctorMomentFamily_C1_bound_compact globalSolution
    (K := Icc k₀ k₁ ×ˢ Icc l u) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp=>⟨hk₀.trans_le hp.1.1,hJ.finite hp.2⟩)
  refine ⟨|Bf|+Bg+1,by positivity,?_⟩
  intro κ hκ s hs
  have hh := hBf s hs
  rw [Real.norm_of_nonneg (by positivity)] at hh
  have hg := hgg (κ,s) ⟨hκ,hs⟩
  dsimp only at hg
  have hnf := norm_nonneg (entireCoefficientMap globalSolution s)
  have hnd := norm_nonneg (deriv (entireCoefficientMap globalSolution) s)
  have hng := norm_nonneg (deriv (correctorMomentFamily globalSolution κ) s)
  exact ⟨by linarith [le_abs_self Bf],by linarith [le_abs_self Bf],by linarith [abs_nonneg Bf]⟩

theorem ExpansionParameterInterval.uniform_shifted_coefficient_smallness
    {k₀ k₁ m l u T : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hT : 0≤T) :
    ∃ P D : ℝ,0<P ∧ 0<D ∧ ∀ p κ t : ℝ,P≤p → κ∈Icc k₀ k₁ → |t|≤T →
      1<p ∧ 1<κ*p ∧ ContDiffAt ℝ 1 (shiftedCoefficient p κ) t ∧
      ‖shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)‖+
        ‖deriv (shiftedCoefficient p κ) t‖≤D/p ∧
      ‖shiftedCoefficient p κ t‖+‖deriv (shiftedCoefficient p κ) t‖≤D := by
  obtain ⟨P,C,hP,hC,hh⟩ := ExpansionParameterInterval.uniform_shifted_coefficient_C1 hJ hk₀ hk hT
  obtain ⟨B,hB,hbounds⟩ := entire_corrector_coefficient_compact_bounds hJ hk₀
  let D := B+C+B*(T+2)
  refine ⟨P,D,hP,by dsimp [D]; positivity,?_⟩
  intro p κ t hp hκ ht
  obtain ⟨hp1,hqp,_hshift,hc,he⟩ := hh p κ t hp hκ ht
  have hp0 := zero_lt_one.trans hp1
  have hρ : (1/p)∈Icc 0 1 := ⟨(one_div_pos.mpr hp0).le,
    (div_le_iff₀ hp0).mpr (by linarith)⟩
  have hs : massRatioParameter globalSolution κ∈Icc l u :=
    ⟨(hJ.contains κ hκ).1.le,(hJ.contains κ hκ).2.le⟩
  obtain ⟨h₀,h₁,hg⟩ := hbounds κ hκ _ hs
  have hsmall := PlanarMatching.Shifted.linear_expansion_smallness hρ hT hB.le hC.le ht h₁ hg hc
    (by
      change ‖shiftedCoefficientError p κ t‖+‖deriv (shiftedCoefficientError p κ) t‖≤C*(1/p)^2
      rw [show C*(1/p)^2=C/p^2 by ring]
      exact he)
  have hval : ‖shiftedCoefficient p κ t-
      entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)‖+
      ‖deriv (shiftedCoefficient p κ) t‖≤(C+B*(T+2))/p := by
    convert hsmall.2 using 1
    ring
  refine ⟨hp1,hqp,hsmall.1,hval.trans ?_,?_⟩
  · exact div_le_div_of_nonneg_right (by dsimp [D]; linarith) hp0.le
  · have hn := norm_sub_le (shiftedCoefficient p κ t)
      (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ))
    have hv : ‖shiftedCoefficient p κ t‖≤
        ‖shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)‖+
        ‖entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)‖ :=
      norm_le_norm_sub_add _ _
    have hfrac : (C+B*(T+2))/p≤C+B*(T+2) :=
      div_le_self (by positivity) hp1.le
    dsimp [D]
    linarith

end RadialPower.Matching
