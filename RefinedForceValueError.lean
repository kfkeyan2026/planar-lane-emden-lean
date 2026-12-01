import RefinedCircleEnergyDecay
import ReducedC1ForceConfiguration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ReducedEquations
open ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

def forceCircleJetFlux (p q R:ℝ) (F:ℝ→ForceCircleJet) : E :=
  R • ∫ θ in -Real.pi..Real.pi,forceJetMap p q (F θ,circleNormal θ)

def circleStressPairFlux (R:ℝ) (A:ℝ→E×E) : E :=
  R • ∫ θ in -Real.pi..Real.pi,crossStress (A θ).1 (A θ).2 (circleNormal θ)

theorem forceCircleJetFlux_actual {X:Type*} (p q R:ℝ) (ξ:X→E)
    (u v:X→E→ℝ) (t:X) :
    forceCircleJetFlux p q R (actualForceCircleJet ξ R u v t)=
      nonlinearForce p q (u t) (v t) (ξ t) R := rfl

theorem circleStressPairFlux_smul (p R:ℝ) (A:ℝ→E×E) :
    circleStressPairFlux R (fun θ=>p • A θ) = p^2 • circleStressPairFlux R A := by
  unfold circleStressPairFlux
  simp only [Prod.smul_fst,Prod.smul_snd,crossStress_smul_smul]
  rw [intervalIntegral.integral_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem circleStressPairFlux_difference_le {R M δ:ℝ}
    (hR:0≤R) (hM:0≤M) (hδ:0≤δ) {A B:ℝ→E×E}
    (hA:Continuous A) (hB:Continuous B)
    (he:∀θ,‖(A θ).1-(B θ).1‖≤δ ∧ ‖(A θ).2-(B θ).2‖≤δ)
    (hb:∀θ,‖(A θ).2‖≤M ∧ ‖(B θ).1‖≤M) :
    ‖circleStressPairFlux R A-circleStressPairFlux R B‖≤12*Real.pi*R*M*δ := by
  have hpoint θ : ‖crossStress (A θ).1 (A θ).2 (circleNormal θ)-
      crossStress (B θ).1 (B θ).2 (circleNormal θ)‖≤6*M*δ := by
    have hh := crossStress_difference_norm_le (A θ).1 (A θ).2 (B θ).1 (B θ).2 (circleNormal θ)
    rw [circleNormal_norm,mul_one] at hh
    have h1 := mul_le_mul (he θ).1 (hb θ).1 (norm_nonneg _) hδ
    have h2 := mul_le_mul (hb θ).2 (he θ).2 (norm_nonneg _) hM
    nlinarith
  unfold circleStressPairFlux
  rw [←smul_sub,←intervalIntegral.integral_sub
    ((crossStress_continuous hA.fst hA.snd circleNormal_continuous).intervalIntegrable _ _)
    ((crossStress_continuous hB.fst hB.snd circleNormal_continuous).intervalIntegrable _ _)]
  exact (refined_circle_integral_norm_le hR _ hpoint).trans_eq (by ring)

/-- Value comparison with arbitrary weighted leading circle gradients.
The nonlinear energy is absorbed into an arbitrary epsilon power. -/
theorem force_circle_value_uniform_epsilon_error {k₀ k₁ D a:ℝ}
    (hk₀:0<k₀) (hD:0≤D) (ha:0≤a) :
    ∃P:ℝ,0<P ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀R M δ:ℝ,
      0≤R→0≤M→0≤δ→∀F:ℝ→ForceCircleJet,∀A:ℝ→E×E,
      Continuous F → Continuous A →
      (∀θ,‖p • (F θ).2.1-(A θ).1‖≤δ ∧ ‖p • (F θ).2.2-(A θ).2‖≤δ) →
      (∀θ,‖p • (F θ).2.2‖≤M ∧ ‖(A θ).1‖≤M) →
      (∀θ,|(F θ).1.1|≤D/p ∧ |(F θ).1.2|≤D/p) →
      ‖p^2 • forceCircleJetFlux p (κ*p) R F-circleStressPairFlux R A‖≤
        12*Real.pi*R*M*δ+2*Real.pi*R*(Real.exp (-(p*concentrationRate κ)))^a := by
  obtain ⟨P,hP,hh⟩ := circleEnergy_uniform_epsilon_decay hk₀ hD ha
  refine ⟨P,hP,?_⟩
  intro p κ hp hκ R M δ hR hM hδ F A hF hA he hb hval
  obtain ⟨hp2,hq2,henergy⟩ := hh p κ hp hκ
  have hp0:0<p := by linarith
  have hq0:0<κ*p := by linarith
  have hen := (henergy R hR (fun θ=>(F θ).1.1) (fun θ=>(F θ).1.2)
    (fun _=>0) (fun _=>0) (fun θ=>⟨(hval θ).1,(hval θ).2,
      by simpa only [abs_zero] using div_nonneg hD hp0.le,
      by simpa only [abs_zero] using div_nonneg hD hp0.le⟩)).1
  have hs := circleStressPairFlux_difference_le hR hM hδ
    (hF.snd.const_smul p) hA he hb
  change ‖circleStressPairFlux R (fun θ=>p • (F θ).2)-circleStressPairFlux R A‖≤_ at hs
  rw [circleStressPairFlux_smul] at hs
  have hene : Continuous (fun θ=>
      ((max (F θ).1.1 0)^(κ*p+1)/(κ*p+1)+(max (F θ).1.2 0)^(p+1)/(p+1)) • circleNormal θ) :=
    ((((hF.fst.fst.max continuous_const).rpow_const (fun _=>Or.inr (by linarith : 0≤κ*p+1))).div_const _).add
      (((hF.fst.snd.max continuous_const).rpow_const (fun _=>Or.inr (by linarith : 0≤p+1))).div_const _)).smul
        circleNormal_continuous
  have hsplit : forceCircleJetFlux p (κ*p) R F = circleStressPairFlux R (fun θ=>(F θ).2)+
      R • ∫ θ in -Real.pi..Real.pi,
        ((max (F θ).1.1 0)^(κ*p+1)/(κ*p+1)+(max (F θ).1.2 0)^(p+1)/(p+1)) • circleNormal θ := by
    unfold forceCircleJetFlux forceJetMap circleStressPairFlux
    rw [intervalIntegral.integral_add
      ((crossStress_continuous hF.snd.fst hF.snd.snd circleNormal_continuous).intervalIntegrable _ _)
      (hene.intervalIntegrable _ _),smul_add]
  rw [hsplit,smul_add,add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hs hen)

end RadialPower.ReducedEquations
