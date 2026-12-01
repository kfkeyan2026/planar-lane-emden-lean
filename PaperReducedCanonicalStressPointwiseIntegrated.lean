import ReducedCanonicalStressPointwiseIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalStressDifferentialIntegrated
import ReducedIntegralPointwiseJoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff Interval
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original canonical stress identity holds at every positive circle
radius strictly inside the available pole-free ball. -/
theorem canonical_interaction_stress_at_radius {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) {ρ R:ℝ} (hρ:0<ρ)
    (hR:0<R) (hRρ:R<4*ρ) (ξ:Fin N→E)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i:Fin N) (cu cv:ℝ) :
    circleStressFlux (ξ i) R
      (DeGiorgi.smoothGradField (fun x=>cu*canonicalGreenSum hΩ hb hg ξ x))
      (DeGiorgi.smoothGradField (fun x=>cv*canonicalGreenSum hΩ hb hg ξ x))=
      (cu*cv) • canonicalInteractionGradient hΩ hb hg ξ i := by
  have hξ j : ξ j∈Ω := hinside j (mem_ball_self (by positivity))
  have hinj : Function.Injective ξ := by
    intro j k he
    by_contra hne
    exact Set.disjoint_left.mp (hsep j k hne) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  have hh := canonicalLocalRegularPart_harmonic hΩ hb hg hρ ξ hinside hsep i
  have hcu : HarmonicOnNhd (fun x=>cu*canonicalLocalRegularPart hΩ hb hg ξ i x)
      (ball (ξ i) (4*ρ)) := hh.const_smul
  have hcv : HarmonicOnNhd (fun x=>cv*canonicalLocalRegularPart hΩ hb hg ξ i x)
      (ball (ξ i) (4*ρ)) := hh.const_smul
  rw [canonicalGreenSum_eq_logPole hΩ hb hg ξ i cu,
    canonicalGreenSum_eq_logPole hΩ hb hg ξ i cv]
  rw [actual_log_pole_stress_fixed_radius hR hRρ hcu.contDiffOn hcv.contDiffOn
    (fun x hx=>(hcu x hx).2.eq_of_nhds) (fun x hx=>(hcv x hx).2.eq_of_nhds)]
  rw [actual_canonical_interaction_gradient hΩ hb hg ξ hξ hinj i,
    DeGiorgi.smoothGradField_smul,DeGiorgi.smoothGradField_smul,
    smul_smul,smul_smul,← add_smul,smul_smul]
  congr 1
  ring

/-- Original 4-rho geometry leaves a genuine open configuration neighborhood
with 7-rho/2 balls. The testing circle itself remains exactly 3-rho. -/
theorem configuration_smaller_ball_geometry {N:ℕ} {Ω:Set E} {ρ:ℝ} (hρ:0<ρ)
    (ξ:Fin N→E) (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {β:Fin N→E} (hβ:β∈ball ξ (ρ/4)) :
    (∀i,ball (β i) (4*(7*ρ/8))⊆Ω) ∧
      (∀i j,i≠j→Disjoint (ball (β i) (4*(7*ρ/8))) (ball (β j) (4*(7*ρ/8)))) := by
  have hdist j : dist (β j) (ξ j)<ρ/4 := by
    have hh := norm_le_pi_norm (β-ξ) j
    change ‖β j-ξ j‖≤‖β-ξ‖ at hh
    exact hh.trans_lt (by simpa only [mem_ball,dist_eq_norm] using hβ)
  have hsub j : ball (β j) (4*(7*ρ/8))⊆ball (ξ j) (4*ρ) := by
    intro x hx
    rw [mem_ball] at hx ⊢
    have hh := dist_triangle x (β j) (ξ j)
    linarith [hdist j]
  exact ⟨fun i => (hsub i).trans (hinside i),
    fun i j hij => (hsep i j hij).mono (hsub i) (hsub j)⟩

theorem circleStress_C1_and_hasFDerivAt_of_joint
    {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (A:X×ℝ→E×E) (R:ℝ) (t₀:X)
    (hf:∀θ∈Icc (-Real.pi) Real.pi,ContDiffAt ℝ 1 A (t₀,θ)) :
    let S := fun t => R • ∫ θ in -Real.pi..Real.pi,
      crossStress (A (t,θ)).1 (A (t,θ)).2 (circleNormal θ)
    ContDiffAt ℝ 1 S t₀ ∧ HasFDerivAt S
      (circleStressDifferential R (fun t θ=>A (t,θ))
        (fun t θ=>movingParameterDerivative A (t,θ)) t₀) t₀ := by
  let U : Set (X×ℝ) := {z | ContDiffAt ℝ 1 A z}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change ContDiffAt ℝ 1 A z at hz
    change ∀ᶠ w in 𝓝 z,ContDiffAt ℝ 1 A w
    exact hz.eventually (by norm_num : (1:ℕ∞ω)≠∞)
  have hsub : ({t₀}:Set X)×ˢIcc (-Real.pi) Real.pi⊆U := by
    rintro ⟨t,θ⟩ ⟨ht,hθ⟩
    have he : t=t₀ := mem_singleton_iff.mp ht
    subst t
    exact hf θ hθ
  obtain ⟨V,W,hV,_hW,ht,hI,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hsub
  have htV : t₀∈V := ht (by simp)
  have hA : ∀z∈V×ˢIcc (-Real.pi) Real.pi,ContDiffAt ℝ 1 A z :=
    fun z hz=>hVW ⟨hz.1,hI hz.2⟩
  have hd t (ht: t∈V) θ (hθ: θ∈Icc (-Real.pi) Real.pi) :
      HasFDerivAt (fun s=>A (s,θ)) (movingParameterDerivative A (t,θ)) t := by
    exact ((hA (t,θ) ⟨ht,hθ⟩).differentiableAt (by norm_num)).hasFDerivAt.comp t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const θ t))
  obtain ⟨hc,hder⟩ := circleStress_configuration_contDiffOn hV R
    (fun t θ=>A (t,θ)) (fun t θ=>movingParameterDerivative A (t,θ))
    (fun z hz=>(hA z hz).continuousAt.continuousWithinAt)
    (fun z hz=>(((hA z hz).continuousAt_fderiv (by norm_num)).clm_comp
      continuousAt_const).continuousWithinAt) hd
  exact ⟨hc.contDiffAt (hV.mem_nhds htV),hder t₀ htV⟩

/-- Pointwise genuine differentiation on the original circle, requiring
only the original geometry at this configuration. No interior-of-K or
open family with unchanged 4-rho balls is assumed. -/
theorem canonical_interaction_gradient_pointwise_differential {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ cu cv:ℝ} (hρ:0<ρ) (hc:cu*cv≠0)
    (ξ:Fin N→E) (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) (i:Fin N) :
    let A := canonicalCircleGradientPair hΩ hb hg ρ cu cv i
    let DA := fun β θ=>movingParameterDerivative
      (fun z:(Fin N→E)×ℝ=>A z.1 z.2) (β,θ)
    ContDiffAt ℝ 1 (fun β=>canonicalInteractionGradient hΩ hb hg β i) ξ ∧
      HasFDerivAt (fun β=>canonicalInteractionGradient hΩ hb hg β i)
        ((cu*cv)⁻¹ • circleStressDifferential (3*ρ) A DA ξ) ξ ∧
      (cu*cv) • fderiv ℝ (fun β=>canonicalInteractionGradient hΩ hb hg β i) ξ =
        circleStressDifferential (3*ρ) A DA ξ := by
  intro A DA
  have hA θ : ContDiffAt ℝ 1 (fun z:(Fin N→E)×ℝ=>A z.1 z.2) (ξ,θ) := by
    have hx : ξ i+(3*ρ) • circleNormal θ∈ball (ξ i) (4*ρ) := by
      simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
      linarith
    apply canonicalCircleGradientPair_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ cu cv i ξ θ
      (fun j=>hinside j (mem_ball_self (by positivity))) (hinside i hx)
    intro j
    by_cases hij:i=j
    · subst j
      intro he
      have hz:(3*ρ) • circleNormal θ=0 := add_left_cancel (he.trans (add_zero _).symm)
      have hn:=congrArg norm hz
      simp only [norm_smul,Real.norm_eq_abs,circleNormal_norm,mul_one,norm_zero,
        abs_of_pos (by positivity : 0<3*ρ)] at hn
      linarith
    · intro he
      exact Set.disjoint_left.mp (hsep i j hij) hx (he.symm ▸ mem_ball_self (by positivity))
  let S := fun β => (3*ρ) • ∫ θ in -Real.pi..Real.pi,
    crossStress (A β θ).1 (A β θ).2 (circleNormal θ)
  obtain ⟨hS,hDS⟩ := circleStress_C1_and_hasFDerivAt_of_joint
    (fun z:(Fin N→E)×ℝ=>A z.1 z.2) (3*ρ) ξ (fun θ _=>hA θ)
  have hevent : (fun β=>canonicalInteractionGradient hΩ hb hg β i) =ᶠ[𝓝 ξ]
      (fun β=>(cu*cv)⁻¹ • S β) := by
    filter_upwards [Metric.ball_mem_nhds ξ (show 0<ρ/4 by positivity)] with β hβ
    obtain ⟨hin,hsep'⟩ := configuration_smaller_ball_geometry hρ ξ hinside hsep hβ
    have hh := canonical_interaction_stress_at_radius hΩ hb hg
      (show 0<7*ρ/8 by positivity) (show 0<3*ρ by positivity)
      (show 3*ρ<4*(7*ρ/8) by linarith) β hin hsep' i cu cv
    change S β=(cu*cv) • canonicalInteractionGradient hΩ hb hg β i at hh
    rw [hh,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hd := (hDS.const_smul (cu*cv)⁻¹).congr_of_eventuallyEq hevent
  refine ⟨(hS.const_smul (cu*cv)⁻¹).congr_of_eventuallyEq hevent,hd,?_⟩
  rw [hd.fderiv,smul_smul,mul_inv_cancel₀ hc,one_smul]

end PlanarArxiv.Construction
