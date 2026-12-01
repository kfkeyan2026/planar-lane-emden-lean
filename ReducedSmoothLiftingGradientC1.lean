import ReducedGreenGradientLifting
import ReducedParameterJetContinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open ProjectionBoundaryRegularity.ClassicalBridge Transport ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def smoothLiftingData (F:P×E→ℝ) (hF:ContDiff ℝ 5 F) (a:P) : liftingData :=
  ⟨fun x=>F (a,x),by
    change ContDiff ℝ 4 (fun x=>F (a,x))
    exact (hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)⟩

def smoothLiftingDataDifferential (F:P×E→ℝ) (hF:ContDiff ℝ 5 F) (a:P) :
    P→ₗ[ℝ]liftingData where
  toFun v := ⟨fun x=>fderiv ℝ (fun q=>F (q,x)) a v,by
    have he : (fun x=>fderiv ℝ (fun q=>F (q,x)) a v) =
        (fun x=>fderiv ℝ F (a,x) (v,0)) := by
      funext x
      exact congrArg (fun A:P→L[ℝ]ℝ=>A v)
        (((hF.differentiable (by norm_num) (a,x)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).prodMk (hasFDerivAt_const x a))).fderiv)
    rw [he]
    exact ((hF.fderiv_right (by norm_num : (4:ℕ∞ω)+1≤5)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const⟩
  map_add' := by intro v w; apply Subtype.ext; funext x; exact map_add _ v w
  map_smul' := by intro c v; apply Subtype.ext; funext x; exact map_smul _ c v

variable {Ω:Set E} [CompactSpace (closure Ω)]
attribute [local instance] gradientNormedAddCommGroup gradientNorm gradientNormedSpace

/-- Actual smooth joint boundary data induce C1 dependence of the whole
closed-domain spatial gradient of their genuine harmonic extensions. -/
theorem smooth_lifting_gradient_contDiff
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (F:P×E→ℝ) (hF:ContDiff ℝ 5 F) :
    ContDiff ℝ 1 (fun a=>liftingGradientMap hΩ hb hgraph (smoothLiftingData F hF a)) := by
  let f := smoothLiftingData F hF
  let D := smoothLiftingDataDifferential F hF
  let T := fun a=>liftingGradientDifferential hΩ hb hgraph (D a)
  have hF3 : ContDiff ℝ 3 F := hF.of_le (by norm_num)
  have hd (a:P) : HasFDerivAt (fun b=>liftingGradientMap hΩ hb hgraph (f b)) (T a) a := by
    apply hasFDerivAt_liftingGradient_of_two_jet_taylor hΩ hb hgraph f (D a) a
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
    obtain ⟨C,hC,hbound⟩ := liftingGradientDifferential_sub_norm (P:=P) hΩ hb hgraph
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

end RadialPower.MatchingGreen
