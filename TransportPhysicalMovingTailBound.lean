import TransportMovingTailBounds
import TransportAmplitudeNormalization
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
namespace RadialPower.Transport
open ProjectionCell

/-- The actual moving physical tail has a common exponentially small value
and first derivative bound. Both the initial parameter and radius move. -/
theorem uniform_physical_moving_tail_bound {k₀ k₁ m l u M ρ V : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hM : 0 ≤ M) (hρ : 0 < ρ) (hV : 0 ≤ V) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ M →
      ∀ L σ r : ℝ → ℝ, ∀ d dL dσ γ : ℝ,
      ρ ≤ d → L 0 = p*concentrationRate κ+ell → σ 0 = s →
      r 0 = Real.exp (L 0)*d → HasDerivAt L dL 0 →
      HasDerivAt σ dσ 0 → HasDerivAt r (γ*r 0) 0 →
      |dL| ≤ V → |dσ| ≤ V → |γ| ≤ V →
      let U := fun t => amplitudeU p (κ*p) (L t)/(κ*p)*originalValueTailU (p,(κ,σ t)) (r t)
      let W := fun t => amplitudeV p (κ*p) (L t)/p*originalValueTailV (p,(κ,σ t)) (r t)
      HasDerivAt U (deriv U 0) 0 ∧ HasDerivAt W (deriv W 0) 0 ∧
        |U 0|+|W 0|+|deriv U 0|+|deriv W 0| ≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hjets⟩ := hJ.uniform_original_tail_parameter_jets hk₀ hk hm 0
  obtain ⟨P₁,C₁,hP₁,hC₁,hmove⟩ := ExpansionParameterInterval.uniform_moving_value_tail_bound hJ hk₀ hk hm
  obtain ⟨P₂,_B,H,_hP₂,_hB,hH,hamp⟩ := actual_amplitudes_uniform_prefactors
    hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hM
  have hlow : 0 < k₀/(2*(1+k₁)) := by have hh := hk₀.trans_le hk; positivity
  obtain ⟨P₃,_hP₃,hscale⟩ := uniform_physical_scale_small (E:=M) hlow hρ
  let T := C₀+2*V*C₀+4*C₁*V+1
  have hT : 0 < T := by dsimp [T]; positivity
  let P := max P₀ (max P₁ (max P₂ (max P₃ (max 2 (2/k₀)))))
  let C := H*T*ρ^(2-m)*Real.exp ((m-2)*M)
  refine ⟨P,C,(zero_lt_one.trans hP₀).trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ s ell hp hκ hs hell L σ r d dL dσ γ hd hL0 hσ0 hr0 hL hσ hr hdL hdσ hγ
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hp
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp₃ : P₃ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp)))
  have hpMax : max 2 (2/k₀) ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp)))
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hpMax
  have hp0 : 0 < p := by linarith
  have hq2 : 2 ≤ κ*p := by
    have hh := (div_le_iff₀ hk₀).mp ((le_max_right _ _).trans hpMax)
    nlinarith [mul_le_mul_of_nonneg_right hκ.1 hp0.le]
  have hq0 : 0 < κ*p := by linarith
  obtain ⟨_,hlam,hupper⟩ := concentrationRate_compact_bounds hk₀ hκ
  obtain ⟨hδ,hδρ⟩ := hscale p (concentrationRate κ) ell hp₃ hlam hell
  have hd0 : 0 < d := hρ.trans_le hd
  have hexp : Real.exp (-(p*concentrationRate κ+ell))*Real.exp (L 0)=1 := by
    rw [hL0,←Real.exp_add]
    simp
  have hr1 : 1 ≤ r 0 := by
    rw [hr0]
    have hh := mul_le_mul_of_nonneg_right (hδρ.trans hd) (Real.exp_pos (L 0)).le
    rw [hexp] at hh
    nlinarith
  obtain ⟨D,hD,hDB⟩ := hmove p hp₁ κ hκ s hs σ r dσ γ hσ0 hσ hr hr1
  have hvals := (((hjets p κ s hp₀ hκ hs).2.2.2 (r 0) hr1).2.2.2.2 0 le_rfl).1
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hvals
  have hDU : |D.1| ≤ ‖D‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le D
  have hDV : |D.2| ≤ ‖D‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le D
  have hDB' : |D.1|+|D.2| ≤ 4*C₁*V*(r 0)^(2-m) := by
    have hh := mul_le_mul_of_nonneg_right (show |γ|+|dσ| ≤ 2*V by linarith)
      (show 0 ≤ C₁*(r 0)^(2-m) by positivity)
    nlinarith
  obtain ⟨hAU,hAV⟩ := Residual.amplitude_curve_hasDerivAt hL p (κ*p)
  have hU := (hAU.div_const (κ*p)).mul hD.fst
  have hW := (hAV.div_const p).mul hD.snd
  change HasDerivAt (fun t => amplitudeU p (κ*p) (L t)/(κ*p)*originalValueTailU (p,(κ,σ t)) (r t)) _ 0 at hU
  change HasDerivAt (fun t => amplitudeV p (κ*p) (L t)/p*originalValueTailV (p,(κ,σ t)) (r t)) _ 0 at hW
  dsimp only at hU hW ⊢
  refine ⟨hU.differentiableAt.hasDerivAt,hW.differentiableAt.hasDerivAt,?_⟩
  rw [hU.deriv,hW.deriv,hσ0]
  obtain ⟨_,_,hA,hB,_,_,hAp,hBp⟩ := hamp p κ (concentrationRate κ) ell hp₂ hκ hupper hell
  rw [←hL0] at hA hB hAp hBp
  have hcoeff := Residual.amplitude_curve_log_bound hp2 hq2 hV hdL
  let a := amplitudeU p (κ*p) (L 0)/(κ*p)
  let b := amplitudeV p (κ*p) (L 0)/p
  let cA := 2*(p+1)/(p*(κ*p)-1)*dL
  let cB := 2*((κ*p)+1)/(p*(κ*p)-1)*dL
  let f := originalValueTailU (p,(κ,s)) (r 0)
  let g := originalValueTailV (p,(κ,s)) (r 0)
  have ha : 0 ≤ a := (div_pos hA hq0).le
  have hb : 0 ≤ b := (div_pos hB hp0).le
  have hprod (w z dw c : ℝ) (hw : 0 ≤ w) (hwH : w ≤ H/p) (hc : |c| ≤ 2*V) :
      |w*z|+|c*w*z+w*dw| ≤ (H/p)*((1+2*V)*|z|+|dw|) := by
    rw [abs_mul,abs_of_nonneg hw]
    have ht := abs_add_le (c*w*z) (w*dw)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hw] at ht
    have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hw (abs_nonneg z))
    have hstep : w*|z|+|c*w*z+w*dw| ≤ w*((1+2*V)*|z|+|dw|) := by nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_right hwH (by positivity))
  have hbu := hprod a f D.1 cA ha hAp hcoeff.1
  have hbv := hprod b g D.2 cB hb hBp hcoeff.2
  have hbound : |a*f|+|b*g|+|cA*a*f+a*D.1|+|cB*b*g+b*D.2| ≤
      (H/p)*(T*(r 0)^(2-m)) := by
    have hvals' := mul_le_mul_of_nonneg_left hvals (show 0 ≤ 1+2*V by positivity)
    have hinside : (1+2*V)*(|f|+|g|)+(|D.1|+|D.2|) ≤ T*(r 0)^(2-m) := by
      dsimp [T,f,g]
      nlinarith [Real.rpow_nonneg (zero_le_one.trans hr1) (2-m)]
    have hh := mul_le_mul_of_nonneg_left hinside (div_pos hH hp0).le
    nlinarith
  have hpower : (r 0)^(2-m) ≤
      ρ^(2-m)*Real.exp ((m-2)*M)*(Real.exp (-(p*concentrationRate κ)))^(m-2) := by
    have hrad : d^(2-m) ≤ ρ^(2-m) := Real.rpow_le_rpow_of_nonpos hρ hd (by linarith)
    have heq : (r 0)^(2-m) = (Real.exp (-(p*concentrationRate κ+ell)))^(m-2)*d^(2-m) := by
      rw [hr0,Real.mul_rpow (Real.exp_pos _).le hd0.le,←Real.exp_mul,←Real.exp_mul,hL0]
      congr 2
      ring
    rw [heq]
    have hh := mul_le_mul (physical_scale_power_bound (p:=p) (lam:=concentrationRate κ) hell (sub_pos.mpr hm).le)
      hrad (Real.rpow_nonneg hd0.le _) (by positivity)
    convert! hh using 1
    ring
  have hlast := mul_le_mul_of_nonneg_left hpower (show 0 ≤ H/p*T by positivity)
  calc
    _ = |a*f|+|b*g|+|cA*a*f+a*D.1|+|cB*b*g+b*D.2| := by
      dsimp [a,b,cA,cB,f,g]
      congr 3 <;> ring
    _ ≤ (H/p)*(T*(r 0)^(2-m)) := hbound
    _ ≤ C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
      dsimp [C]
      convert! hlast using 1 <;> ring

end RadialPower.Transport
