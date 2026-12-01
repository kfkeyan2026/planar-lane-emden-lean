import RefinedFullCircleStressDerivative
import ReducedForcePointwiseJoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectionCell ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem full_circle_slice_continuous {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F:X×ℝ→Y) (t:X) (hF:∀θ,ContDiffAt ℝ 1 F (t,θ)) :
    Continuous (fun θ=>F (t,θ)) ∧
      Continuous (fun θ=>movingParameterDerivative F (t,θ)) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hF θ).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  · apply continuous_iff_continuousAt.mpr
    intro θ
    exact (((hF θ).continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const).comp
      (continuousAt_const.prodMk continuousAt_id)

/-- Actual force and actual leading stress are differentiated internally
from their joint circle jets. The estimates concern their true Frechet
derivatives, with separate field-value and field-derivative errors. -/
theorem actual_force_flux_C0_C1_comparison {X:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {k₀ k₁ B a:ℝ} (hk₀:0<k₀) (hB:0≤B) (ha:0≤a) :
    ∃P:ℝ,0<P ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀R δ₀ δ₁:ℝ,
      0≤R→0≤δ₀→0≤δ₁→δ₀≤1→δ₁≤1→
      ∀ξ:X→E,∀u v:X→E→ℝ,∀L:X×ℝ→ForceCircleJet,∀t:X,
      let F:=fun z:X×ℝ=>actualForceCircleJet ξ R u v z.1 z.2
      (∀θ,ContDiffAt ℝ 1 F (t,θ)) →
      (∀θ,ContDiffAt ℝ 1 L (t,θ)) →
      (∀θ,‖L (t,θ)‖≤B ∧ ‖movingParameterDerivative L (t,θ)‖≤B) →
      (∀θ,‖p • F (t,θ)-L (t,θ)‖≤δ₀ ∧
        ‖p • movingParameterDerivative F (t,θ)-movingParameterDerivative L (t,θ)‖≤δ₁) →
      let Q:=fun s=>nonlinearForce p (κ*p) (u s) (v s) (ξ s) R
      let S:=fun s=>circleStressPairFlux R (fun θ=>(L (s,θ)).2)
      ContDiffAt ℝ 1 Q t ∧ ContDiffAt ℝ 1 S t ∧
        ‖p^2 • Q t-S t‖≤12*Real.pi*R*(B+2)*δ₀+
          2*Real.pi*R*(Real.exp (-(p*concentrationRate κ)))^a ∧
        ‖p^2 • fderiv ℝ Q t-fderiv ℝ S t‖≤24*Real.pi*R*(B+2)*(δ₀+δ₁)+
          2*Real.pi*R*(Real.exp (-(p*concentrationRate κ)))^a := by
  obtain ⟨P,hP,hcompare⟩ := full_force_jet_uniform_epsilon_comparison
    (X:=X) (k₁:=k₁) hk₀ hB ha
  refine ⟨P,hP,?_⟩
  intro p κ hp hκ R δ₀ δ₁ hR hδ₀ hδ₁ hδ₀1 hδ₁1 ξ u v L t F hF hL hbase herr Q S
  have hp0:0<p := hP.trans_le hp
  have hq0:0<κ*p := mul_pos (hk₀.trans_le hκ.1) hp0
  have hFs := full_circle_slice_continuous F t hF
  have hLs := full_circle_slice_continuous L t hL
  have hbound := hcompare p κ hp hκ R δ₀ δ₁ hR hδ₀ hδ₁ hδ₀1 hδ₁1
    (fun θ=>F (t,θ)) (fun θ=>L (t,θ))
    (fun θ=>movingParameterDerivative F (t,θ))
    (fun θ=>movingParameterDerivative L (t,θ)) hFs.1 hLs.1 hFs.2 hLs.2 hbase herr
  obtain ⟨hQc,hQd⟩ := nonlinearForce_C1_and_hasFDerivAt_of_joint_circle hp0 hq0 R ξ u v t
    (fun θ _=>hF θ)
  obtain ⟨hSc,hSd⟩ := full_circle_stress_C1_hasFDerivAt L R t (fun θ _=>hL θ)
  refine ⟨hQc,hSc,?_,?_⟩
  · exact hbound.1
  · rw [hQd.fderiv,hSd.fderiv]
    exact hbound.2

end RadialPower.ReducedEquations
