import AllPathSourceRobinDomainFunctional
import ReducedPhysicalAnnulusDivergence
import ReducedStressCoordinates
import ReducedPoleLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Interval

namespace PlanarPDE.AllPathSourceRobin

open RadialPower.ReducedEquations
open RadialPower.ProjectedLinear

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem punctured_component_contDiffAt
    {H : V → V} {x : V} (hH : ContDiffAt ℝ 1 H x) (i : Fin 2) :
    ContDiffAt ℝ 1 (fun y => H y i) x := by
  exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp x hH

private theorem punctured_component_fderiv
    {H : V → V} {x : V} (hH : DifferentiableAt ℝ H x)
    (i : Fin 2) (v : V) :
    fderiv ℝ (fun y => H y i) x v = (fderiv ℝ H x v) i := by
  have hd :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x hH.hasFDerivAt
  exact congrArg (fun L : V →L[ℝ] ℝ => L v) hd.fderiv

theorem punctured_field_boundary_flux_eq_circle (D : Domain)
    (Γ : BoundaryGaussFunctional D) {a : V} {R : ℝ}
    (hR : 0 < R) (hball : closedBall a (2*R) ⊆ D.region)
    {F : V → V}
    (hFc : ContinuousOn F (closure D.region \ {a}))
    (hF1 : ContDiffOn ℝ 1 F (D.region \ {a}))
    (hdiv : ∀ x∈D.region,x≠a → planarDivergence F x=0) :
    Γ.flux F = ∫ θ in -Real.pi..Real.pi,
      R * (F (physicalCircle a R θ) 0 * Real.cos θ +
        F (physicalCircle a R θ) 1 * Real.sin θ) := by
  classical
  let b : ContDiffBump a :=
    { rIn := R / 4
      rOut := R / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let H : V → V := fun x => (1 - b x) • F x
  let A : Set V := {x | ‖x - a‖ ∈ Icc (R / 8) R}
  have hb : ContDiff ℝ 1 (fun x : V => 1 - b x) :=
    contDiff_const.sub b.contDiff
  have hpunct : IsOpen (D.region \ {a}) :=
    D.isOpen.sdiff isClosed_singleton
  have hzero (x : V) (hx : dist x a < R / 4) :
      H =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
    have hx' : x ∈ ball a b.rIn := by
      simpa only [mem_ball, b] using hx
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx'] with y hy
    simp only [Pi.one_apply] at hy
    simp only [H, hy, sub_self, zero_smul]
  have hsame (x : V) (hx : R / 2 < dist x a) :
      H =ᶠ[𝓝 x] F := by
    have hn : x ∉ tsupport b := by
      rw [b.tsupport_eq]
      simpa only [mem_closedBall, b, not_le] using hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [H, hy, sub_zero, one_smul]
  have hHa : ContDiffAt ℝ 1 H a := by
    have he := hzero a (by simpa using (show 0 < R / 4 by positivity))
    exact contDiffAt_const.congr_of_eventuallyEq he
  have hH (x : V) (hx : x ∈ D.region) : ContDiffAt ℝ 1 H x := by
    by_cases hxa : x = a
    · subst x
      exact hHa
    · have hxp : x ∈ D.region \ {a} := ⟨hx, by simpa using hxa⟩
      exact hb.contDiffAt.smul
        ((hF1 x hxp).contDiffAt (hpunct.mem_nhds hxp))
  have hH1 : ContDiffOn ℝ 1 H D.region :=
    fun x hx => (hH x hx).contDiffWithinAt
  have hHc : ContinuousOn H (closure D.region) := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact hHa.continuousAt.continuousWithinAt
    · have hxp : x ∈ closure D.region \ {a} := ⟨hx, by simpa using hxa⟩
      have hf := (hFc x hxp).mono_of_mem_nhdsWithin
        (show closure D.region \ {a} ∈ 𝓝[closure D.region] x from
          inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds
              (isOpen_compl_singleton.mem_nhds (by simpa using hxa))))
      exact hb.continuous.continuousAt.continuousWithinAt.smul hf
  have hboundary : EqOn F H (frontier D.region) := by
    intro x hx
    have hxnot : x ∉ D.region := by
      rw [frontier, D.isOpen.interior_eq] at hx
      exact hx.2
    have hdist : 2 * R < dist x a := by
      by_contra hn
      exact hxnot (hball (by simpa only [mem_closedBall] using le_of_not_gt hn))
    exact ((hsame x (by linarith)).eq_of_nhds).symm
  have hAsub : A ⊆ D.region := by
    intro x hx
    apply hball
    rw [mem_closedBall, dist_eq_norm]
    exact hx.2.trans (by linarith)
  have hAclosed : IsClosed A :=
    isClosed_Icc.preimage (continuous_id.sub continuous_const).norm
  have hAcompact : IsCompact A := by
    apply (isCompact_closedBall a R).of_isClosed_subset hAclosed
    intro x hx
    simpa only [mem_closedBall, dist_eq_norm] using hx.2
  have hAzero : ∀ x ∈ D.region \ A, planarDivergence H x = 0 := by
    intro x hx
    have hn : ¬(R / 8 ≤ ‖x - a‖ ∧ ‖x - a‖ ≤ R) := hx.2
    by_cases hi : ‖x - a‖ < R / 8
    · have he := hzero x (by rw [dist_eq_norm]; linarith)
      rw [planarDivergence, he.fderiv_eq]
      simp
    · have ho : R < ‖x - a‖ := by
        have hh : R / 8 ≤ ‖x - a‖ := le_of_not_gt hi
        exact lt_of_not_ge (fun hh' => hn ⟨hh, hh'⟩)
      have he := hsame x (by rw [dist_eq_norm]; linarith)
      have hxa : x ≠ a := by
        intro heq
        subst x
        simp only [sub_self, norm_zero] at ho
        linarith
      rw [planarDivergence, he.fderiv_eq]
      exact hdiv x hx.1 hxa
  have hdc : ContinuousOn (planarDivergence H) A := by
    intro x hx
    have hf : ContinuousAt (fderiv ℝ H) x := by
      exact (hH x (hAsub hx)).continuousAt_fderiv (by norm_num)
    have hc0 : ContinuousAt
        (fun y => (fderiv ℝ H y (EuclideanSpace.single 0 1)) 0) x := by
      exact (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.continuousAt.comp
        (hf.clm_apply continuousAt_const)
    have hc1 : ContinuousAt
        (fun y => (fderiv ℝ H y (EuclideanSpace.single 1 1)) 1) x := by
      exact (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous.continuousAt.comp
        (hf.clm_apply continuousAt_const)
    exact (hc0.add hc1).continuousWithinAt
  have hiA : IntegrableOn (planarDivergence H) A :=
    hdc.integrableOn_compact hAcompact
  have hiD : IntegrableOn (planarDivergence H) D.region :=
    hiA.of_forall_sdiff_eq_zero D.isOpen.measurableSet hAzero
  have heA :
      (∫ x in D.region, planarDivergence H x) =
        ∫ x in A, planarDivergence H x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      D.isOpen.measurableSet hAsub hAzero
  have ha :=
    physical_annulus_divergence
      (F := fun x => H x 0) (G := fun x => H x 1)
      (ξ := a) (r := R / 8) (R := R)
      (by positivity) (by linarith)
      (fun x hx => punctured_component_contDiffAt (hH x (hAsub hx)) 0)
      (fun x hx => punctured_component_contDiffAt (hH x (hAsub hx)) 1)
  have hder :
      (∫ x in A, planarDivergence H x) =
        ∫ x in A,
          fderiv ℝ (fun y => H y 0) x (EuclideanSpace.single 0 1) +
            fderiv ℝ (fun y => H y 1) x (EuclideanSpace.single 1 1) := by
    apply setIntegral_congr_fun hAclosed.measurableSet
    intro x hx
    dsimp only
    rw [punctured_component_fderiv
        ((hH x (hAsub hx)).differentiableAt one_ne_zero),
      punctured_component_fderiv
        ((hH x (hAsub hx)).differentiableAt one_ne_zero)]
    rfl
  have hcircle (s : ℝ) (hs : 0 ≤ s) (θ : ℝ) :
      ‖physicalCircle a s θ - a‖ = s := by
    rw [← dist_eq_norm, physicalCircle_eq_circle]
    exact circlePoint_dist a hs θ
  have hinner (θ : ℝ) : H (physicalCircle a (R / 8) θ) = 0 := by
    have hm : physicalCircle a (R / 8) θ ∈ closedBall a b.rIn := by
      rw [mem_closedBall, dist_eq_norm, hcircle (R / 8) (by positivity)]
      dsimp only [b]
      linarith
    simp only [H, b.one_of_mem_closedBall hm, sub_self, zero_smul]
  have houter (θ : ℝ) :
      H (physicalCircle a R θ) = F (physicalCircle a R θ) := by
    have hm : b.rOut ≤ dist (physicalCircle a R θ) a := by
      rw [dist_eq_norm, hcircle R hR.le]
      dsimp only [b]
      linarith
    simp only [H, b.zero_of_le_dist hm, sub_zero, one_smul]
  calc
    Γ.flux F = Γ.flux H := Γ.congr hboundary
    _ = ∫ x in D.region, planarDivergence H x := (Γ.gauss hHc hH1 hiD).symm
    _ = ∫ x in A, planarDivergence H x := heA
    _ = ∫ x in A,
        fderiv ℝ (fun y => H y 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y => H y 1) x (EuclideanSpace.single 1 1) := hder
    _ = _ := by
      simpa only [A, hinner, houter, PiLp.zero_apply, zero_mul,
        zero_add, mul_zero, intervalIntegral.integral_zero, sub_zero] using ha

end PlanarPDE.AllPathSourceRobin
