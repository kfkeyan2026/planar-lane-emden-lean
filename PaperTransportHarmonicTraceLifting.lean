import PaperTransportWeakC2Lifting
import PaperTransportC2HarmonicReplacement
import PaperC2HarmonicLiftC1
import ProjectionClassicalHarmonicUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower ProjectionWeak SignedGreen PlanarPDE.NormalizedBoundary
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original classical harmonic family has a genuine variational trace
and closed C1 regularity already on a C2 domain. Only C1 is required by
parameter differentiation; no closed C2 conclusion is silently imposed. -/
theorem harmonic_smooth_trace_memH01 {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {H F : E→ℝ} (hH : ContinuousOn H (closure Ω))
    (hHharm : HarmonicOnNhd H Ω) (hF : ContDiff ℝ 4 F)
    (htrace : EqOn H F (frontier Ω)) :
    IsWeakHarmonic Ω H ∧ DeGiorgi.MemH01 (fun x=>H x-F x) Ω ∧
      ContDiffOn ℝ 1 H (closure Ω) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  let source : E→ℝ := fun x=>-Laplacian.laplacian F x
  have hs : Continuous source :=
    (continuous_iff_continuousAt.mpr fun _=>hF2.contDiffAt.continuousAt_laplacian).neg
  let P : E→ℝ := fun x=>F x-H x
  have hPc : ContinuousOn P (closure Ω) := hF.continuous.continuousOn.sub hH
  have hP : IsH01Poisson Ω source P := by
    by_cases hne : Ω.Nonempty
    · let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
      apply BoundaryRegularity.signed_C2_isH01Poisson D hgraph hPc
        (fun x hx=>sub_eq_zero.mpr (htrace hx).symm)
        (fun x hx=>hF2.contDiffAt.sub (hHharm x hx).1) hs.continuousOn
      intro x hx
      change -Laplacian.laplacian (F-H) x = _
      rw [hF2.contDiffAt.laplacian_sub (hHharm x hx).1,(hHharm x hx).2.self_of_nhds]
      simp only [source,Pi.zero_apply,sub_zero]
    · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨v,hv,_⟩ := l2_poisson_exists_unique hΩ hb
        (show MemLp source 2 (volume.restrict Ω) by simp [he])
      exact hv.congr_ae (by simp [Filter.EventuallyEq,he])
  obtain ⟨W,hW,hWt,_⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hb hF1
  obtain ⟨hQzero,hQtest⟩ := harmonic_replacement_difference_poisson hΩ hb hF2 hW hWt
  have hQ : IsH01Poisson Ω source (fun x=>F x-W x) :=
    isH01Poisson_of_compact_tests hΩ (continuous_memLp_two_bounded hΩ hb hs) hQzero hQtest
  have he := hQ.ae_unique hΩ hb hP
  have ha : W =ᵐ[volume.restrict Ω] H := by
    filter_upwards [he] with x hx
    change F x-W x=F x-H x at hx
    linarith
  have hHz : DeGiorgi.MemH01 (fun x=>H x-F x) Ω := by
    have hpneg := hP.1.smul (-1)
    convert hpneg using 1
    funext x
    dsimp only [P]
    ring
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hs.continuousOn
  have hB : ∀ᵐ x ∂volume.restrict Ω, |source x| ≤ max M 0 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (show |source x| ≤ M by simpa only [Real.norm_eq_abs] using hM x (subset_closure hx)).trans (le_max_left _ _)
  obtain ⟨C,_hC,hbound⟩ := bounded_forcing_existing_solution_C1 hΩ hb hgraph
  have hP1 := (hbound source hs.aestronglyMeasurable (max M 0) (le_max_right _ _) hB P hP hPc).1
  have heq : H=fun x=>F x-P x := by funext x; dsimp only [P]; ring
  refine ⟨smooth_weak_harmonic_congr_ae hW ha,hHz,?_⟩
  rw [heq]
  exact hF1.contDiffOn.sub hP1

end PlanarArxiv.Construction

