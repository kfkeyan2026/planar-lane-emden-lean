import ConstructedNondegenerateMomentIdentity
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperReducedActualTranslationGram
import PaperTransportCorrectionDifferentialData
import TransportCorrectionTestingSupport
import LinearTestingWeightIntegrals

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate RadialPower.TransportCorrection RadialPower.Nondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Residual.Spatial
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem testing_cutoff_plateau {N:ℕ} {ρ:ℝ} (hρ:0<ρ) {ξ:Fin N→E}
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ ζ:ℝ→ℝ} (hχcut:∀r,2*ρ≤r→χ r=0)
    (hone:∀r, 0 ≤ r → r ≤ 13*ρ/4 → ζ r=1) (hcut:∀r,7*ρ/2≤r→ζ r=0)
    (δ:Fin N→ℝ) (i j:Fin N) (h:Fin 2) (x:E) :
    translationTestingWeight χ (δ j) (ξ j) h x*ζ ‖x-ξ i‖=
      if i=j then translationTestingWeight χ (δ j) (ξ j) h x else 0 := by
  classical
  by_cases hx:2*ρ≤‖x-ξ j‖
  · simp only [translationTestingWeight,hχcut _ hx,zero_mul,ite_self]
  · have hj:‖x-ξ j‖<2*ρ:=lt_of_not_ge hx
    by_cases hij:i=j
    · subst i
      rw [if_pos rfl,hone _ (norm_nonneg _) (by linarith),mul_one]
    · have hjball:x∈ball (ξ j) (4*ρ):=by rw [mem_ball,dist_eq_norm]; linarith
      have hnot:x∉ball (ξ i) (4*ρ):=fun hi=>Set.disjoint_left.mp (hsep i j hij) hi hjball
      have hi:4*ρ≤‖x-ξ i‖:=by simpa only [mem_ball,dist_eq_norm,not_lt] using hnot
      rw [if_neg hij,hcut _ (by linarith),mul_zero]

theorem testing_domain_integral_eq_ball {N:ℕ} {Ω:Set E} {ρ:ℝ}
    (hρ:0<ρ) {ξ:Fin N→E} (hinside:∀j,ball (ξ j) (4*ρ)⊆Ω)
    {χ:ℝ→ℝ} (hχcut:∀r,2*ρ≤r→χ r=0)
    (δ:Fin N→ℝ) (j:Fin N) (h:Fin 2) (f:E→ℝ) :
    (∫x in Ω,translationTestingWeight χ (δ j) (ξ j) h x*f x)=
      ∫x in ball (ξ j) (3*ρ),translationTestingWeight χ (δ j) (ξ j) h x*f x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro x hx
    have hd:3*ρ≤‖x-ξ j‖:=by simpa only [mem_ball,dist_eq_norm,not_lt] using hx
    simp only [translationTestingWeight,hχcut _ (by linarith),zero_mul]
  · intro x hx
    have hn:x∉ball (ξ j) (4*ρ):=fun hi=>hx (hinside j hi)
    have hd:4*ρ≤‖x-ξ j‖:=by simpa only [mem_ball,dist_eq_norm,not_lt] using hn
    simp only [translationTestingWeight,hχcut _ (by linarith),zero_mul]

variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
  {K:Set (Fin N→E)}

def actualTangentMoment
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ:ℝ→ℝ) (YU YV:E→ℝ) (j:Fin N) (h:Fin 2):ℝ :=
  ∫x in Ω,d.testingWeight χ (j,h) x*(YU x+YV x)

/-- The ordinary tangent moment is the transported moment minus the true
spatial translation Gram. The original support geometry supplies the Kronecker factor. -/
theorem actual_tangent_moment_identity
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    {χ ζ:ℝ→ℝ} {η C:ℝ} (a:ActualNonlinearCorrection d χ η C)
    (hρ:0<ρ) (hχ:Continuous χ) (hζ:Continuous ζ)
    (hinside:∀j,ball (d.ξ j) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (hχcut:∀r,2*ρ≤r→χ r=0)
    (hone:∀r, 0 ≤ r → r ≤ 13*ρ/4 → ζ r=1) (hcut:∀r,7*ρ/2≤r→ζ r=0)
    (YU YV:E→ℝ) (hYU:Continuous YU) (hYV:Continuous YV)
    (i j:Fin N) (k h:Fin 2) :
    let s:=d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))
    s*actualTangentMoment d χ YU YV j h+
        (if i=j then actualNonlinearTranslationGram d χ a j h k else 0)=
      s*(∫x in ball (d.ξ j) (3*ρ),d.testingWeight χ (j,h) x*
        ((YU x+YV x)+ζ ‖x-d.ξ i‖*
          coordinatePartial (fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)) k x)) := by
  classical
  intro s
  let F:=fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)
  have hsub:closedBall (d.ξ j) (3*ρ)⊆Ω:=
    (closedBall_subset_ball (by linarith : 3*ρ<4*ρ)).trans (hinside j)
  have hFC:∀x∈closedBall (d.ξ j) (3*ρ),ContDiffAt ℝ 1 F x:=fun x hx=>
    (((a.correctedU_C1.add a.correctedV_C1).mono subset_closure) x (hsub hx)).contDiffAt
      (hΩ.mem_nhds (hsub hx))
  have hQ:Continuous (d.testingWeight χ (j,h)):=translationTestingWeight_continuous hχ _ _ _
  have hI:IntegrableOn (fun x=>d.testingWeight χ (j,h) x*(YU x+YV x)) (ball (d.ξ j) (3*ρ)):=
    ((hQ.mul (hYU.add hYV)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hJ:IntegrableOn (fun x=>d.testingWeight χ (j,h) x*
      (ζ ‖x-d.ξ i‖*coordinatePartial F k x)) (ball (d.ξ j) (3*ρ)):=by
    have hz:Continuous (fun x:E=>ζ ‖x-d.ξ i‖):=hζ.comp (continuous_id.sub continuous_const).norm
    exact ((hQ.continuousOn.mul (hz.continuousOn.mul (coordinatePartial_continuousOn hFC k))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hplateau (x:E):d.testingWeight χ (j,h) x*ζ ‖x-d.ξ i‖=
      if i=j then d.testingWeight χ (j,h) x else 0:=
    testing_cutoff_plateau hρ hsep hχcut hone hcut
      (fun l=>Real.exp (-(d.p*concentrationRate d.κ+(d.z l).1))) i j h x
  have he:(∫x in ball (d.ξ j) (3*ρ),d.testingWeight χ (j,h) x*
      (ζ ‖x-d.ξ i‖*coordinatePartial F k x))=
      if i=j then ∫x in ball (d.ξ j) (3*ρ),d.testingWeight χ (j,h) x*coordinatePartial F k x else 0:=by
    by_cases hij:i=j
    · rw [if_pos hij]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x=>by dsimp only; rw [←mul_assoc,hplateau,if_pos hij]
    · rw [if_neg hij]
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun x=>by
        dsimp only
        rw [←mul_assoc,hplateau,if_neg hij,zero_mul]
        rfl
  change s*actualTangentMoment d χ YU YV j h+_ = s*(∫x in ball (d.ξ j) (3*ρ),
    d.testingWeight χ (j,h) x*((YU x+YV x)+ζ ‖x-d.ξ i‖*coordinatePartial F k x))
  have hsplit : (fun x:E=>d.testingWeight χ (j,h) x*((YU x+YV x)+ζ ‖x-d.ξ i‖*coordinatePartial F k x)) =
      (fun x:E=>d.testingWeight χ (j,h) x*(YU x+YV x)+d.testingWeight χ (j,h) x*(ζ ‖x-d.ξ i‖*coordinatePartial F k x)) := by
    funext x
    exact mul_add _ _ _
  rw [hsplit,integral_add hI hJ,he]
  have hbase:=testing_domain_integral_eq_ball hρ hinside hχcut
    (fun l=>Real.exp (-(d.p*concentrationRate d.κ+(d.z l).1))) j h (fun x=>YU x+YV x)
  change actualTangentMoment d χ YU YV j h=_ at hbase
  rw [hbase]
  by_cases hij:i=j
  · simp only [if_pos hij,actualNonlinearTranslationGram]
    dsimp only [s,F,ActualLinearBackground.testingWeight]
    ring
  · simp only [if_neg hij,add_zero,ActualLinearBackground.testingWeight]

end PlanarArxiv.Construction
