import PaperTransportHarmonicC1Lifting
import ProjectionWeakActualProjection

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A C2 datum has an actual weak harmonic representative with genuine
closed-domain C1 regularity and its literal boundary values. -/
theorem C2_harmonic_replacement_exists {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ H : E → ℝ,IsWeakHarmonic Ω H ∧
      DeGiorgi.MemH01 (fun x => H x-f x) Ω ∧
      ContDiffOn ℝ 1 H (closure Ω) ∧ EqOn H f (frontier Ω) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let source : E → ℝ := fun x => -Laplacian.laplacian f x
  have hs : Continuous source :=
    (continuous_iff_continuousAt.mpr fun _ => hf.contDiffAt.continuousAt_laplacian).neg
  have hsLp := continuous_memLp_two_bounded hΩ hb hs
  by_cases hne : Ω.Nonempty
  swap
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨W,hW,hWt,_⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hb hf1
    exact ⟨W,hW,hWt,by simp [he],by simp [he]⟩
  let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hs.continuousOn
  have hB : ∀ᵐ x ∂volume.restrict Ω, |source x| ≤ max M 0 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (show |source x|≤M by simpa only [Real.norm_eq_abs] using hM x (subset_closure hx)).trans (le_max_left _ _)
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hsTop : MemLp source (⊤ : ENNReal) (volume.restrict Ω) :=
    MemLp.of_bound hs.aestronglyMeasurable (max M 0) (by simpa only [Real.norm_eq_abs] using hB)
  obtain ⟨A,_hA,hsolve⟩ := bounded_potential_closed_C1_bound D hgraph
  obtain ⟨_,hPc,hP,hPb,_⟩ := hsolve source hsTop
  let P := GreenOperator.potential D hgraph source
  obtain ⟨W,hW,hWt,_hWu⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hb hf1
  obtain ⟨hQzero,hQtest⟩ := harmonic_replacement_difference_poisson hΩ hb hf hW hWt
  have hQ : IsH01Poisson Ω source (fun x => f x-W x) :=
    isH01Poisson_of_compact_tests hΩ hsLp hQzero hQtest
  have he := hQ.ae_unique hΩ hb hP
  let H : E → ℝ := fun x => f x-P x
  have ha : W =ᵐ[volume.restrict Ω] H := by
    filter_upwards [he] with x hx
    dsimp only [H]
    linarith
  refine ⟨H,smooth_weak_harmonic_congr_ae hW ha,?_,hf1.contDiffOn.sub hPc,?_⟩
  · have hpneg := hP.1.smul (-1)
    have heq : (fun x => H x-f x) = fun x => (-1:ℝ)*P x := by
      funext x
      dsimp only [H]
      ring
    rw [heq]
    exact hpneg
  · intro x hx
    change f x-P x=f x
    rw [show P x=0 from hPb hx,sub_zero]

end PlanarArxiv.Construction


