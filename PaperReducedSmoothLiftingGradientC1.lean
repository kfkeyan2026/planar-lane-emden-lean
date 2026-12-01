import ReducedSmoothLiftingGradientC1
import PaperReducedGreenGradientLifting
import ReducedParameterJetContinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.MatchingGreen RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open ProjectionBoundaryRegularity.ClassicalBridge Transport ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

variable {Ω:Set E} [CompactSpace (closure Ω)]
attribute [local instance] gradientNormedAddCommGroup gradientNorm gradientNormedSpace

/-- Actual smooth joint boundary data induce C1 dependence of the whole
closed-domain spatial gradient of their genuine harmonic extensions. -/
theorem smooth_lifting_gradient_contDiff
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (F:P×E→ℝ) (hF:ContDiff ℝ 5 F) :
    ContDiff ℝ 1 (fun a=>liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (smoothLiftingData F hF a)) := by
  let f := smoothLiftingData F hF
  let D := smoothLiftingDataDifferential F hF
  let T := fun a=>liftingGradientDifferential hΩ hb hgraph hholder hα₀ hα₀1 (D a)
  have hF3 : ContDiff ℝ 3 F := hF.of_le (by norm_num)
  have hd (a:P) : HasFDerivAt (fun b=>liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (f b)) (T a) a := by
    apply hasFDerivAt_liftingGradient_of_two_jet_taylor hΩ hb hgraph hholder hα₀ hα₀1 f (D a) a
    intro ε hε
    have hto : Tendsto (fun h:P=>a+h) (𝓝 0) (𝓝 a) := by
      have hc : Continuous (fun h:P=>a+h) := continuous_const.add continuous_id
      simpa only [add_zero] using hc.tendsto (0:P)
    have hh := hto.eventually (compact_two_jet_parameter_taylor hb.isCompact_closure F hF3 a ε hε)
    filter_upwards [hh] with h hh
    intro x hx j hj
    change ‖iteratedFDeriv ℝ j (fun y=>F (a+h,y)-F (a,y)-fderiv ℝ (fun q=>F (q,y)) a h) x‖≤ε*‖h‖
    simpa only [add_sub_cancel_left] using hh x hx j hj
  have hTc : Continuous T := by
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨C,hC,hbound⟩ := liftingGradientDifferential_sub_norm (P:=P) hΩ hb hgraph hholder hα₀ hα₀1
    change Tendsto T (𝓝 a) (𝓝 (T a))
    apply (Metric.tendsto_nhds (α:=P→L[ℝ]C(closure Ω,E→L[ℝ]ℝ))).mpr
    intro ε hε
    have heps : 0<ε/(2*C) := by positivity
    filter_upwards [parameter_two_jet_derivative_continuity hb.isCompact_closure F hF3 a
      (ε/(2*C)) heps] with b hb
    have hh := hbound (D b) (D a) (ε/(2*C)) heps.le hb
    have hc : C*(ε/(2*C))=ε/2 := by field_simp [hC.ne']
    rw [hc] at hh
    change dist (T b) (T a)<ε
    rw [dist_eq_norm (T b) (T a)]
    exact hh.trans_lt (half_lt_self hε)
  rw [contDiff_iff_contDiffAt]
  intro a
  apply contDiffAt_one_iff.mpr
  exact ⟨T,univ,univ_mem,hTc.continuousOn,fun b _=>hd b⟩

end PlanarArxiv.Construction
