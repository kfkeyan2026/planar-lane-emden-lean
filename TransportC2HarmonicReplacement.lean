import TransportHarmonicC1Lifting
import ProjectionWeakActualProjection

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A C2 datum has an actual weak harmonic representative with genuine
closed-domain C1 regularity and its literal boundary values. -/
theorem C2_harmonic_replacement_exists {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ H : E → ℝ,IsWeakHarmonic Ω H ∧
      DeGiorgi.MemH01 (fun x => H x-f x) Ω ∧
      ContDiffOn ℝ 1 H (closure Ω) ∧ EqOn H f (frontier Ω) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let source : E → ℝ := fun x => -Laplacian.laplacian f x
  have hs : Continuous source :=
    (continuous_iff_continuousAt.mpr fun _ => hf.contDiffAt.continuousAt_laplacian).neg
  have hsLp := continuous_memLp_two_bounded hΩ hb hs
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨C,_hC,hsolve⟩ := bounded_forcing_dirichlet_C1 hΩ hb hgraph
  have hB : ∀ᵐ x ∂volume.restrict Ω,|source x| ≤ max M 0 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have hMx : |source x| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM x (subset_closure hx)
    exact hMx.trans (le_max_left _ _)
  obtain ⟨P,hPc,hP,hPb,_hPbound,_hPu⟩ := hsolve source hs.aestronglyMeasurable
    (max M 0) (le_max_right _ _) hB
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
    rw [hPb hx,sub_zero]

end RadialPower.Transport
