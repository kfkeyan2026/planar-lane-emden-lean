import RefinedForceValueError
import RefinedForceOperatorError
import ReducedC1FullJetErrorSupply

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

/-- Full value/gradient jets give separate C0 and full derivative-operator
errors for arbitrary weighted leading fields. No force error is assumed. -/
theorem full_force_jet_uniform_epsilon_comparison {X:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {k₀ k₁ B a:ℝ}
    (hk₀:0<k₀) (hB:0≤B) (ha:0≤a) :
    ∃P:ℝ,0<P ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀R δ₀ δ₁:ℝ,
      0≤R→0≤δ₀→0≤δ₁→δ₀≤1→δ₁≤1→
      ∀F L:ℝ→ForceCircleJet,∀DF DL:ℝ→X→L[ℝ]ForceCircleJet,
      Continuous F → Continuous L → Continuous DF → Continuous DL →
      (∀θ,‖L θ‖≤B ∧ ‖DL θ‖≤B) →
      (∀θ,‖p • F θ-L θ‖≤δ₀ ∧ ‖p • DF θ-DL θ‖≤δ₁) →
      ‖p^2 • forceCircleJetFlux p (κ*p) R F-circleStressPairFlux R (fun θ=>(L θ).2)‖≤
        12*Real.pi*R*(B+2)*δ₀+2*Real.pi*R*(Real.exp (-(p*concentrationRate κ)))^a ∧
      ‖p^2 • nonlinearForceDifferential p (κ*p) R (fun _:X=>F) (fun _:X=>DF) 0-
        circleStressDifferential R (fun _:X=>fun θ=>(L θ).2)
          (fun _:X=>fun θ=>(ContinuousLinearMap.snd ℝ (ℝ×ℝ) (E×E)).comp (DL θ)) 0‖≤
        24*Real.pi*R*(B+2)*(δ₀+δ₁)+2*Real.pi*R*(Real.exp (-(p*concentrationRate κ)))^a := by
  obtain ⟨P₀,hP₀,hvalue⟩ := force_circle_value_uniform_epsilon_error
    (k₁:=k₁) (D:=B+2) hk₀ (by positivity) ha
  obtain ⟨P₁,hP₁,hoperator⟩ := nonlinearForce_differential_uniform_epsilon_error
    (X:=X) (k₁:=k₁) (D:=B+2) hk₀ (by positivity) ha
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p κ hp hκ R δ₀ δ₁ hR hδ₀ hδ₁ hδ₀1 hδ₁1 F L DF DL hF hL hDF hDL hbase herr
  have hp₀:P₀≤p := (le_max_left _ _).trans hp
  have hp₁:P₁≤p := (le_max_right _ _).trans hp
  have hp0:0<p := hP₀.trans_le hp₀
  have hsum:0≤δ₀+δ₁ := add_nonneg hδ₀ hδ₁
  have hsupply θ := full_circle_jet_error_supply hp0 hB hsum
    (show B+(δ₀+δ₁)≤B+2 by linarith) (F θ) (L θ) (DF θ) (DL θ)
    (hbase θ).1 (hbase θ).2
    ((herr θ).1.trans (le_add_of_nonneg_right hδ₁))
    ((herr θ).2.trans (le_add_of_nonneg_left hδ₀))
  have hgrad : Continuous (fun θ=>(ContinuousLinearMap.snd ℝ (ℝ×ℝ) (E×E)).comp (DL θ)) :=
    continuous_const.clm_comp hDL
  constructor
  · apply hvalue p κ hp₀ hκ R (B+2) δ₀ hR (by positivity) hδ₀ F (fun θ=>(L θ).2) hF hL.snd
    · intro θ
      exact ⟨(forceCircleJet_component_bounds (p • F θ-L θ)).2.2.1.trans (herr θ).1,
        (forceCircleJet_component_bounds (p • F θ-L θ)).2.2.2.trans (herr θ).1⟩
    · exact fun θ=>(hsupply θ).2.2.1
    · exact fun θ=>(hsupply θ).2.2.2.2.1
  · apply hoperator p hp₁ κ hκ R (B+2) (δ₀+δ₁) hR (by positivity) hsum
      F DF (fun θ=>(L θ).2)
      (fun θ=>(ContinuousLinearMap.snd ℝ (ℝ×ℝ) (E×E)).comp (DL θ))
      hF hDF hL.snd hgrad
    · exact fun θ=>(hsupply θ).1
    · exact fun v hv θ=>(hsupply θ).2.1 v hv
    · exact fun θ=>(hsupply θ).2.2.1
    · exact fun v hv θ=>(hsupply θ).2.2.2.1 v hv
    · exact fun θ=>(hsupply θ).2.2.2.2.1
    · exact fun v hv θ=>(hsupply θ).2.2.2.2.2 v hv

end RadialPower.ReducedEquations
