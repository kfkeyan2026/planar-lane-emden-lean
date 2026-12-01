import ReducedC1MovingCircleStress
import ReducedC1MovingCircleEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem circle_slice_continuousOn {Y : Type*} [TopologicalSpace Y]
    {S : Set ℝ} {F : ℝ → ℝ → Y}
    (hF : ContinuousOn (fun z : ℝ×ℝ => F z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    {t : ℝ} (ht : t∈S) : ContinuousOn (F t) (Icc (-Real.pi) Real.pi) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ => ⟨ht,hθ⟩)

/-- Differentiation of the literal original nonlinear force from actual
moving-circle values and gradients. This includes both the quadratic
stress and the positive-part boundary energy. -/
theorem nonlinearForce_hasDerivAt_of_moving_circle_jets {S : Set ℝ} (hS : IsOpen S)
    {t₀ p q : ℝ} (ht : t₀∈S) (hp : 0<p) (hq : 0<q) (R : ℝ)
    (ξ : ℝ → E) (u v : ℝ → E → ℝ)
    (DU DV : ℝ → ℝ → ℝ) (DGU DGV : ℝ → ℝ → E)
    (hU : ContinuousOn (fun z : ℝ×ℝ => u z.1 (ξ z.1+R • circleNormal z.2))
      (S ×ˢ Icc (-Real.pi) Real.pi))
    (hV : ContinuousOn (fun z : ℝ×ℝ => v z.1 (ξ z.1+R • circleNormal z.2))
      (S ×ˢ Icc (-Real.pi) Real.pi))
    (hGU : ContinuousOn (fun z : ℝ×ℝ => DeGiorgi.smoothGradField (u z.1) (ξ z.1+R • circleNormal z.2))
      (S ×ˢ Icc (-Real.pi) Real.pi))
    (hGV : ContinuousOn (fun z : ℝ×ℝ => DeGiorgi.smoothGradField (v z.1) (ξ z.1+R • circleNormal z.2))
      (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDU : ContinuousOn (fun z : ℝ×ℝ => DU z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDV : ContinuousOn (fun z : ℝ×ℝ => DV z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDGU : ContinuousOn (fun z : ℝ×ℝ => DGU z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDGV : ContinuousOn (fun z : ℝ×ℝ => DGV z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hdU : ∀ t∈S,∀ θ∈Icc (-Real.pi) Real.pi,
      HasDerivAt (fun s => u s (ξ s+R • circleNormal θ)) (DU t θ) t)
    (hdV : ∀ t∈S,∀ θ∈Icc (-Real.pi) Real.pi,
      HasDerivAt (fun s => v s (ξ s+R • circleNormal θ)) (DV t θ) t)
    (hdGU : ∀ t∈S,∀ θ∈Icc (-Real.pi) Real.pi,
      HasDerivAt (fun s => DeGiorgi.smoothGradField (u s) (ξ s+R • circleNormal θ)) (DGU t θ) t)
    (hdGV : ∀ t∈S,∀ θ∈Icc (-Real.pi) Real.pi,
      HasDerivAt (fun s => DeGiorgi.smoothGradField (v s) (ξ s+R • circleNormal θ)) (DGV t θ) t) :
    HasDerivAt (fun t => nonlinearForce p q (u t) (v t) (ξ t) R)
      (circleStressFirstVariation R
        (fun θ => DeGiorgi.smoothGradField (u t₀) (ξ t₀+R • circleNormal θ))
        (fun θ => DeGiorgi.smoothGradField (v t₀) (ξ t₀+R • circleNormal θ)) (DGU t₀) (DGV t₀)+
       circleEnergyFirstVariation R p q
        (fun θ => u t₀ (ξ t₀+R • circleNormal θ))
        (fun θ => v t₀ (ξ t₀+R • circleNormal θ)) (DU t₀) (DV t₀)) t₀ := by
  have hstress := moving_circleStressFlux_hasDerivAt hS ht R ξ
    (fun t => DeGiorgi.smoothGradField (u t)) (fun t => DeGiorgi.smoothGradField (v t))
    DGU DGV hGU hGV hDGU hDGV hdGU hdGV
  have henergy := moving_circleEnergyFlux_hasDerivAt hS ht hp hq R ξ u v DU DV
    hU hV hDU hDV hdU hdV
  apply (hstress.add henergy).congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds ht] with t htS
  have hn := circleNormal_continuous.continuousOn (s := Icc (-Real.pi) Real.pi)
  have ha := circle_slice_continuousOn
    (F := fun t θ => DeGiorgi.smoothGradField (u t) (ξ t+R • circleNormal θ)) hGU htS
  have hb := circle_slice_continuousOn
    (F := fun t θ => DeGiorgi.smoothGradField (v t) (ξ t+R • circleNormal θ)) hGV htS
  have hc : ContinuousOn (fun θ => crossStress
      (DeGiorgi.smoothGradField (u t) (ξ t+R • circleNormal θ))
      (DeGiorgi.smoothGradField (v t) (ξ t+R • circleNormal θ)) (circleNormal θ))
      (Icc (-Real.pi) Real.pi) := by
    unfold crossStress
    exact (((hb.inner (𝕜:=ℝ) hn).smul ha).add ((ha.inner (𝕜:=ℝ) hn).smul hb)).sub
      ((ha.inner (𝕜:=ℝ) hb).smul hn)
  have hum : ContinuousOn (fun θ => max (u t (ξ t+R • circleNormal θ)) 0)
      (Icc (-Real.pi) Real.pi) :=
    fun θ hθ => (circle_slice_continuousOn
      (F := fun t θ => u t (ξ t+R • circleNormal θ)) hU htS θ hθ).max continuousWithinAt_const
  have hvm : ContinuousOn (fun θ => max (v t (ξ t+R • circleNormal θ)) 0)
      (Icc (-Real.pi) Real.pi) :=
    fun θ hθ => (circle_slice_continuousOn
      (F := fun t θ => v t (ξ t+R • circleNormal θ)) hV htS θ hθ).max continuousWithinAt_const
  have he : ContinuousOn (fun θ => nonlinearEnergy p q (u t) (v t) (ξ t+R • circleNormal θ) • circleNormal θ)
      (Icc (-Real.pi) Real.pi) := by
    exact (((hum.rpow_const (fun _ _ => Or.inr (show 0 ≤ q+1 by linarith))).div_const (q+1)).add
      ((hvm.rpow_const (fun _ _ => Or.inr (show 0 ≤ p+1 by linarith))).div_const (p+1))).smul hn
  unfold nonlinearForce circleStressFlux circleEnergyFlux
  rw [intervalIntegral.integral_add
    (hc.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
    (he.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])),smul_add]
  rfl

end RadialPower.ReducedEquations
