import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualCircleStress

import PaperReducedActualCircleEnergy



set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6000000

noncomputable section

open Set Filter Metric

open scoped Topology BigOperators BoundedContinuousFunction

open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction

open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen

  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)



theorem actual_nonlinear_force_reduced_limit {N:ℕ} {Ω:Set E}

    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)

    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)

    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc:ℝ}

    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀  ≤  k₁)

    (hm:2+σ < m) (hρ:0 < ρ) (hH:0  ≤  H) (hCg:0  ≤  Cg) (hCr:0  ≤  Cr)

    {K:Set (Fin N→E)} (hK:IsCompact K)

    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)

    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))

    (hσ:0 < σ) (hσ2:σ  ≤  2) (hη:0 < η) (hη1:η < 1) (hηm:η  ≤  m-2-σ)

    {χ:ℝ→ℝ} (hχb:∀s,|χ s|  ≤  1) (hχ:ContDiff ℝ 1 χ)

    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM:0 < M) (hCc:0  ≤  Cc) :

    ∃P C:ℝ,0 < P ∧ 0 < C ∧

      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →

      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,

      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η

      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z

      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)

        (closedDatumExtension z.1) (closedDatumExtension z.2) c →

      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →

      ∀i:Fin N,

      ‖(d.p^2/(canonicalOuterCoefficientU d.κ*canonicalOuterCoefficientV d.κ)) •

        nonlinearForce d.p (d.κ*d.p)

          (fun y=>d.sumU y+closedDatumExtension z.1 y)

          (fun y=>d.sumV y+closedDatumExtension z.2 y) (d.ξ i) (3*ρ)-

          canonicalInteractionGradient hΩ hb hgraph d.ξ i‖ ≤ C*Real.log d.p/d.p := by

  obtain ⟨P₀,D₀,hP₀,hD₀,hStress⟩:=actual_corrected_circle_stress_interaction

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep

    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc

  obtain ⟨P₁,D₁,hP₁,hD₁,hEnergy⟩:=actual_corrected_circle_energy_decay

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hρ hH hη hM hK hinside hsep

  obtain ⟨B,b,_hB,hb0,hCoeffs⟩:=canonical_outer_coefficients_uniform_bounds hk₀ hk

  refine ⟨P₀+P₁+Real.exp 1,2*(D₀+D₁)/b,by positivity,by positivity,?_⟩

  intro d hd z c a F hs hz hc i

  have hp:0 < d.p:=by linarith [d.hp]

  have hlog:1 ≤ Real.log d.p:=by

    have hh:=Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ d.p by linarith)

    simpa only [Real.log_exp] using hh

  let u:=fun y:E=>d.sumU y+closedDatumExtension z.1 y

  let v:=fun y:E=>d.sumV y+closedDatumExtension z.2 y

  let G:=canonicalInteractionGradient hΩ hb hgraph d.ξ i

  let A:=canonicalOuterCoefficientU d.κ*canonicalOuterCoefficientV d.κ

  have hAb:b ≤ A:=(hCoeffs d.κ d.hκ).2

  have hA:0 < A:=hb0.trans_le hAb

  have ha:0 ≤ a:=(Real.rpow_pos_of_pos (Real.exp_pos _) _).le

  have hzs:‖z.1‖+‖z.2‖ ≤ max (2*M) Cc*a:=by

    have hsum:‖z.1‖+‖z.2‖ ≤ 2*M*a:=by

      have :=norm_fst_le z

      have :=norm_snd_le z

      linarith

    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)

  have hcs:(∑j,|c j|) ≤ max (2*M) Cc*a/d.p:=

    hc.trans (div_le_div_of_nonneg_right

      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha) hp.le)

  let correction:=closedSolutionCorrection d hχ.continuous z c hs hzs hcs

  have hball:closedBall (d.ξ i) (3*ρ)⊆Ω:=by

    intro x hx

    apply hinside d.ξ d.hξ i

    exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith))

  have hu:∀x∈closedBall (d.ξ i) (3*ρ),ContDiffAt ℝ 1 u x:=by

    intro x hx

    exact ((correction.correctedU_C1.mono subset_closure) x (hball hx)).contDiffAt (hΩ.mem_nhds (hball hx))

  have hv:∀x∈closedBall (d.ξ i) (3*ρ),ContDiffAt ℝ 1 v x:=by

    intro x hx

    exact ((correction.correctedV_C1.mono subset_closure) x (hball hx)).contDiffAt (hΩ.mem_nhds (hball hx))

  have hsplit:=nonlinearForce_split hp (show 0 < d.κ*d.p by linarith [d.hq])

    (by positivity : 0 ≤ 3*ρ) hu hv

  change nonlinearForce d.p (d.κ*d.p) u v (d.ξ i) (3*ρ)=

    circleStressFlux (d.ξ i) (3*ρ) (DeGiorgi.smoothGradField u) (DeGiorgi.smoothGradField v)+

    circleEnergyFlux (d.ξ i) (3*ρ) (nonlinearEnergy d.p (d.κ*d.p) u v) at hsplit

  have hS:=hStress d (by linarith [Real.exp_pos (1:ℝ)]) z c hs hz hc i

  have hE:=hEnergy d (by linarith [Real.exp_pos (1:ℝ)]) z hz i

  change ‖d.p^2 • circleStressFlux (d.ξ i) (3*ρ) (DeGiorgi.smoothGradField u)

    (DeGiorgi.smoothGradField v)-A • G‖ ≤ _ at hS

  change ‖d.p^2 • circleEnergyFlux (d.ξ i) (3*ρ) (nonlinearEnergy d.p (d.κ*d.p) u v)‖ ≤ _ at hE

  have hraw:‖d.p^2 • nonlinearForce d.p (d.κ*d.p) u v (d.ξ i) (3*ρ)-A • G‖ ≤

      2*(D₀+D₁)*Real.log d.p/d.p:=by

    rw [hsplit,smul_add]

    have he: d.p^2 • circleStressFlux (d.ξ i) (3*ρ) (DeGiorgi.smoothGradField u) (DeGiorgi.smoothGradField v)+

        d.p^2 • circleEnergyFlux (d.ξ i) (3*ρ) (nonlinearEnergy d.p (d.κ*d.p) u v)-A • G=

        (d.p^2 • circleStressFlux (d.ξ i) (3*ρ) (DeGiorgi.smoothGradField u) (DeGiorgi.smoothGradField v)-A • G)+

        d.p^2 • circleEnergyFlux (d.ξ i) (3*ρ) (nonlinearEnergy d.p (d.κ*d.p) u v):=by abel

    rw [he]

    calc

      _ ≤ D₀*(1+Real.log d.p)/d.p+D₁/d.p := (norm_add_le _ _).trans (add_le_add hS hE)

      _ ≤ 2*(D₀+D₁)*Real.log d.p/d.p:=by

        rw [←add_div]

        apply div_le_div_of_nonneg_right _ hp.le

        nlinarith

  have hid:(d.p^2/A) • nonlinearForce d.p (d.κ*d.p) u v (d.ξ i) (3*ρ)-G=

      A⁻¹ • (d.p^2 • nonlinearForce d.p (d.κ*d.p) u v (d.ξ i) (3*ρ)-A • G):=by

    rw [smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ (ne_of_gt hA),one_smul]

    congr 2

    exact div_eq_inv_mul _ _

  change ‖(d.p^2/A) • nonlinearForce d.p (d.κ*d.p) u v (d.ξ i) (3*ρ)-G‖ ≤ _

  rw [hid,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA)]

  have hinv:A⁻¹ ≤ b⁻¹:=inv_le_inv₀ hA hb0 |>.mpr hAb

  calc

    _ ≤ b⁻¹*(2*(D₀+D₁)*Real.log d.p/d.p):=

      mul_le_mul hinv hraw (norm_nonneg _) (inv_nonneg.mpr hb0.le)

    _ = _:=by ring



end PlanarArxiv.Construction

