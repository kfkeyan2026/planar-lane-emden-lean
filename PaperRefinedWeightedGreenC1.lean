import RefinedWeightedGreenC1
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedWeightedGreenStress
import PaperReducedCanonicalStressPointwiseIntegrated

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem canonicalRobin_smoothGrad_contDiffAt {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {x:E} (hx:x∈Ω) :
    ContDiffAt ℝ 1 (DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg)) x := by
  have hreg : ContDiffAt ℝ 1 (fun z:E×E=>(InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun y=>regularPartJoint hΩ hb hg (y,z.1)) z.2)) (x,x) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (regularPart_spatial_gradient_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1)).contDiffAt
      ((hΩ.prod hΩ).mem_nhds (show (x,x)∈Ω×ˢΩ from ⟨hx,hx⟩))
  have hc := (hreg.comp (f := fun y:E=>(y,y)) x
    (contDiffAt_id.prodMk contDiffAt_id)).const_smul (2:ℝ)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [canonicalRobin_smoothGrad_eq_twice_regular hΩ hb hg hy,
    smoothGradField_eq_gradient]
  rfl

/-- The exact weighted reduced field is genuinely C1 in all center coordinates.
Its Green mixed derivatives come from the actual Dirichlet kernel. -/
theorem canonicalWeightedReducedField_contDiffAt {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {α β:(Fin N→E)→Fin N→ℝ} {ξ:Fin N→E}
    (hα:ContDiffAt ℝ 1 α ξ) (hβ:ContDiffAt ℝ 1 β ξ)
    (hξ:∀j,ξ j∈Ω) (hinj:Function.Injective ξ) (i:Fin N)
    (hαi:α ξ i≠0) (hβi:β ξ i≠0) :
    ContDiffAt ℝ 1 (fun z=>canonicalWeightedReducedField hΩ hb hg z (α z) (β z) i) ξ := by
  have ha j := (contDiffAt_pi.mp hα) j
  have hb' j := (contDiffAt_pi.mp hβ) j
  have hR := (canonicalRobin_smoothGrad_contDiffAt hΩ hb hg hholder hα₀ hα₀1 (hξ i)).comp ξ
    (contDiff_apply ℝ E i).contDiffAt
  have hG j (hj:j∈Finset.univ.erase i) :
      ContDiffAt ℝ 1 (fun z:Fin N→E=>DeGiorgi.smoothGradField
        (fun x=>canonicalGreen hΩ hb hg (x,z j)) (z i)) ξ := by
    have hm : (ξ j,ξ i)∈greenGradientDomain Ω :=
      ⟨hξ j,hξ i,fun he=>(Finset.mem_erase.mp hj).1 (hinj he).symm⟩
    have hc : ContDiffAt ℝ 1 (fun z:E×E=>DeGiorgi.smoothGradField
        (fun x=>canonicalGreen hΩ hb hg (x,z.1)) z.2) (ξ j,ξ i) :=
      (canonicalGreen_smoothGradField_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1).contDiffAt
        ((greenGradientDomain_isOpen hΩ).mem_nhds hm)
    exact hc.comp (f := fun z:Fin N→E=>(z j,z i)) ξ
      ((contDiff_apply ℝ E j).contDiffAt.prodMk (contDiff_apply ℝ E i).contDiffAt)
  apply hR.sub
  apply ContDiffAt.sum
  intro j hj
  exact (((ha j).div (ha i) hαi).add ((hb' j).div (hb' i) hβi)).smul (hG j hj)

/-- The literal normalized circle stress, not only its algebraic formula,
is C1 at the original configuration, including boundary points of a compact
configuration set. A true open configuration neighborhood is used. -/
theorem canonical_weighted_normalized_circle_contDiffAt {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {α β:(Fin N→E)→Fin N→ℝ} {ξ:Fin N→E}
    (hα:ContDiffAt ℝ 1 α ξ) (hβ:ContDiffAt ℝ 1 β ξ)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i:Fin N) (hαi:α ξ i≠0) (hβi:β ξ i≠0) :
    let F := fun z:Fin N→E => (α z i*β z i)⁻¹ • circleStressFlux (z i) (3*ρ)
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg z (α z)))
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg z (β z)))
    ContDiffAt ℝ 1 F ξ ∧
      F =ᶠ[𝓝 ξ] (fun z=>canonicalWeightedReducedField hΩ hb hg z (α z) (β z) i) ∧
      fderiv ℝ F ξ = fderiv ℝ
        (fun z=>canonicalWeightedReducedField hΩ hb hg z (α z) (β z) i) ξ := by
  intro F
  have hξ j : ξ j∈Ω := hinside j (mem_ball_self (by positivity))
  have hinj : Function.Injective ξ := by
    intro j k he
    by_contra hne
    exact Set.disjoint_left.mp (hsep j k hne) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  have he : F =ᶠ[𝓝 ξ]
      (fun z=>canonicalWeightedReducedField hΩ hb hg z (α z) (β z) i) := by
    filter_upwards [ball_mem_nhds ξ (by positivity : 0<ρ/4),
      ((contDiffAt_pi.mp hα) i).continuousAt.eventually_ne hαi,
      ((contDiffAt_pi.mp hβ) i).continuousAt.eventually_ne hβi] with z hz ha hb'
    obtain ⟨hi,hs⟩ := configuration_smaller_ball_geometry hρ ξ hinside hsep hz
    exact canonical_weighted_green_normalized_stress hΩ hb hg
      (by positivity : 0<7*ρ/8) (by positivity : 0<3*ρ) (by linarith : 3*ρ<4*(7*ρ/8))
      z hi hs (α z) (β z) i ha hb'
  have hc := canonicalWeightedReducedField_contDiffAt hΩ hb hg hholder hα₀ hα₀1 hα hβ hξ hinj i hαi hβi
  exact ⟨hc.congr_of_eventuallyEq he,he,he.fderiv_eq⟩

end PlanarArxiv.Construction
