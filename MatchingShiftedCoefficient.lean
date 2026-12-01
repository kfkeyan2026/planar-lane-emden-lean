import MatchingShiftedCompactBounds
import MatchingSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching

/-- The literal shifted four-coefficient error used in the matching system. -/
def shiftedCoefficientError (p κ t : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)-
    (1/p) • (t • deriv (entireCoefficientMap globalSolution) (massRatioParameter globalSolution κ)+
      correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ))

/-- Same J, common p threshold, and the actual t derivative: all four
named finite-power coefficients have the original shifted C1 expansion. -/
theorem ExpansionParameterInterval.uniform_shifted_coefficient_C1
    {k₀ k₁ m l u T : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hT : 0≤T) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ t : ℝ,P≤p → κ∈Icc k₀ k₁ → |t|≤T →
      1<p ∧ 1<κ*p ∧ massRatioParameter globalSolution κ+t/p∈Icc l u ∧
      ContDiffAt ℝ 1 (shiftedCoefficientError p κ) t ∧
      ‖shiftedCoefficientError p κ t‖+‖deriv (shiftedCoefficientError p κ) t‖≤C/p^2 := by
  obtain ⟨δ,C,hδ,hC,hrem⟩ := hJ.uniform_named_coefficient_C1_remainder hk₀
  obtain ⟨Ps,hPs,hsmooth⟩ := hJ.uniform_coefficient_fixed_order_smooth_p hk₀ 1
  obtain ⟨Pt,hPt,hshift⟩ := hJ.uniform_shift hk₀ hk hT
  obtain ⟨B,hB,hdd,hgd⟩ := shifted_coefficient_compact_derivative_bounds hJ hk₀
  let P := max 1 (max (1/δ) (max Ps Pt))
  let D := 2*C+B*(T^2+2*T+1)
  have hP : 0<P := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨P,D,hP,hD,?_⟩
  intro p κ t hp hκ ht
  have hp0 : 0<p := hP.trans_le hp
  have hp1 : 1≤p := (le_max_left _ _).trans hp
  have hpδ : 1/δ≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpPs : Ps≤p := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hp))
  have hpPt : Pt≤p := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hp))
  have hρδ : 1/p≤δ := (div_le_iff₀ hp0).mpr (by
    have hh := (div_le_iff₀ hδ).mp hpδ
    nlinarith)
  have hρ1 : 1/p≤1 := (div_le_iff₀ hp0).mpr (by simpa using hp1)
  have hb := hshift p κ t hpPt hκ ht
  have ha : massRatioParameter globalSolution κ∈Icc l u :=
    ⟨(hJ.contains κ hκ).1.le,(hJ.contains κ hκ).2.le⟩
  obtain ⟨hpp,hqp,hf⟩ := hsmooth p κ _ hpPs hκ hb
  have hfs : ContDiffAt ℝ 1 (finiteCoefficientMap (1/p) κ)
      (massRatioParameter globalSolution κ+t/p) :=
    hf.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hR := (hrem κ hκ _ hb (1/p) ⟨one_div_pos.mpr hp0,hρδ⟩).2.2.2
  have hid : shiftedCoefficientError p κ=
      PlanarMatching.Shifted.shiftedError (finiteCoefficientMap (1/p) κ)
        (entireCoefficientMap globalSolution) (correctorMomentFamily globalSolution κ)
        (massRatioParameter globalSolution κ) (1/p) := by
    funext t
    simp only [shiftedCoefficientError,shiftedCoefficient,PlanarMatching.Shifted.shiftedError,
      show (1/p)*t=t/p by ring]
  have hbound := PlanarMatching.Shifted.shifted_error_C1_bound hB.le hC.le hT
    (show (1/p)∈Icc 0 1 from ⟨(one_div_pos.mpr hp0).le,hρ1⟩)
    (fun s hs=>entireCoefficientMap_contDiffAt globalSolution (hJ.finite hs) 2) hdd
    (fun s hs=>(correctorMomentFamily_contDiffAt globalSolution (hJ.finite hs)
      (hk₀.trans_le hκ.1) 1).differentiableAt (by norm_num))
    (hgd κ hκ) ha
    (by simpa only [show (1/p)*t=t/p by ring] using hb) ht
    (by simpa only [show (1/p)*t=t/p by ring] using hfs)
    (by simpa only [coefficientC1Remainder,show (1/p)*t=t/p by ring] using hR)
  refine ⟨hpp,hqp,hb,?_,?_⟩
  · rw [hid]
    exact hbound.1
  · rw [hid]
    convert hbound.2 using 1
    dsimp [D]
    ring

end RadialPower.Matching
