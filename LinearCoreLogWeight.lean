import LinearCoreLogBall
import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped BigOperators
namespace RadialPower.ProjectedLinear
open Residual ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_residualWeight_log_core {N:ℕ} {ρ H σ:ℝ}
    (hρ:0<ρ) (hH:0≤H) (hσ:0<σ) :
    ∃C:ℝ,0<C ∧ ∀p κ:ℝ,1≤p→0<κ→∀ell:Fin N→ℝ,(∀j,|ell j|≤H)→
      ∀ξ:Fin N→E,(∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))→
      ∀i:Fin N,
      let δ:=fun j=>Real.exp (-(p*concentrationRate κ+ell j))
      IntegrableOn (fun x:E=>|Real.log (‖x-ξ i‖/δ i)| *residualWeight σ δ ξ x) (ball (ξ i) (3*ρ)) ∧
      (∫x in ball (ξ i) (3*ρ),|Real.log (‖x-ξ i‖/δ i)| *residualWeight σ δ ξ x)≤C*p := by
  classical
  obtain ⟨Cb,hCb,hball⟩:=actual_core_log_ball_bound (show 0<3*ρ by positivity) hH
  let Co:=ρ^(-(2+σ))*Real.exp (H*σ)
  let K:ℝ:=1+N*Co
  have hCo:0≤Co := by dsimp [Co]; positivity
  have hK:0≤K := by dsimp [K]; positivity
  have hmass:0≤coreLogMass (2+σ) := core_log_mass_nonneg _
  let C:=coreLogMass (2+σ)+K*Cb+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro p κ hp hκ ell hell ξ hsep i
  dsimp only
  let δ:=fun j=>Real.exp (-(p*concentrationRate κ+ell j))
  let L:=fun x:E=>|Real.log (‖x-ξ i‖/δ i)|
  let W:=fun x:E=>(1/(δ i)^2)*coreLogDensity (2+σ) (‖x-ξ i‖/δ i)
  have hd (j:Fin N):0<δ j := Real.exp_pos _
  have hW:Integrable W := core_log_physical_integrable (by linarith) (hd i) (ξ i)
  obtain ⟨hL,hLb⟩:=hball p κ (ell i) hp hκ (hell i) (ξ i)
  have hwb:∀x∈ball (ξ i) (3*ρ),residualWeight σ δ ξ x ≤ scaledBubbleWeight σ (δ i) (ξ i) x+K := by
    intro x hx
    have hsum:∑j,scaledBubbleWeight σ (δ j) (ξ j) x ≤ scaledBubbleWeight σ (δ i) (ξ i) x+N*Co := by
      calc
        _ ≤ ∑j,((if j=i then scaledBubbleWeight σ (δ i) (ξ i) x else 0)+Co) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj:j=i
          · simp only [hj,ite_true]; linarith
          · rw [if_neg hj,zero_add]
            exact actual_other_weight_bound (by linarith) hκ (hell j) hρ hσ.le (ξ j) x
              (other_core_distance hρ (hsep i j (Ne.symm hj)) hx)
        _ = _ := by simp [Finset.sum_add_distrib]
    dsimp only [residualWeight,K]
    linarith
  have hown:∀x:E,L x*scaledBubbleWeight σ (δ i) (ξ i) x≤W x := by
    intro x
    have he:scaledBubbleWeight σ (δ i) (ξ i) x=
        (1/(δ i)^2)*(1+‖x-ξ i‖/δ i)^(-(2+σ)) := by
      rw [Real.rpow_neg (by positivity : 0≤1+‖x-ξ i‖/δ i)]
      dsimp [scaledBubbleWeight]
      ring
    rw [he]
    calc
      _ ≤ (1+L x)*((1/(δ i)^2)*(1+‖x-ξ i‖/δ i)^(-(2+σ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by dsimp [L,W,coreLogDensity]; ring
  have hbound:∀x∈ball (ξ i) (3*ρ),L x*residualWeight σ δ ξ x≤W x+K*L x := by
    intro x hx
    have hh:=mul_le_mul_of_nonneg_left (hwb x hx) (show 0≤L x from abs_nonneg _)
    nlinarith only [hh,hown x]
  have hwj (j:Fin N):Continuous (scaledBubbleWeight σ (δ j) (ξ j)) := by
    have hbpos (x:E):0<1+‖x-ξ j‖/δ j :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (norm_nonneg _) (hd j).le)
    change Continuous (fun x:E=>1/((δ j)^2*(1+‖x-ξ j‖/δ j)^(2+σ)))
    apply continuous_const.div
      (continuous_const.mul ((continuous_const.add
        ((continuous_id.sub continuous_const).norm.div_const (δ j))).rpow_const
          (fun x=>Or.inl (hbpos x).ne')))
    intro x
    exact mul_ne_zero (pow_ne_zero 2 (hd j).ne') (Real.rpow_pos_of_pos (hbpos x) _).ne'
  have hw:Continuous (residualWeight σ δ ξ) :=
    continuous_const.add (continuous_finsetSum _ (fun j _=>hwj j))
  have hLm:Measurable L :=
    (Real.measurable_log.comp ((continuous_id.sub continuous_const).norm.div_const (δ i)).measurable).abs
  have hi:IntegrableOn (fun x:E=>L x*residualWeight σ δ ξ x) (ball (ξ i) (3*ρ)) := by
    apply (hW.integrableOn.add (hL.const_mul K)).mono'
      (hLm.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    change ‖L x*residualWeight σ δ ξ x‖≤W x+K*L x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0≤L x from abs_nonneg _)
      (zero_le_one.trans (residualWeight_bounds σ δ ξ hd x).1))]
    exact hbound x hx
  refine ⟨hi,?_⟩
  have hIle:=integral_mono_ae hi (hW.integrableOn.add (hL.const_mul K))
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx; exact hbound x hx)
  simp only [Pi.add_apply] at hIle
  rw [integral_add hW.integrableOn (hL.const_mul K)] at hIle
  rw [integral_const_mul K] at hIle
  have hWI:(∫x in ball (ξ i) (3*ρ),W x)≤coreLogMass (2+σ) := by
    have hh:=setIntegral_le_integral (s:=ball (ξ i) (3*ρ)) hW (ae_of_all _ (fun x=>by
      dsimp [W]; exact mul_nonneg (by positivity)
        (core_log_density_nonneg _ (div_nonneg (norm_nonneg _) (hd i).le))))
    simpa only [W,core_log_physical_integral _ (hd i) (ξ i)] using hh
  change _≤C*p
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_left hLb hK,mul_le_mul_of_nonneg_left hp hmass]

end RadialPower.ProjectedLinear
