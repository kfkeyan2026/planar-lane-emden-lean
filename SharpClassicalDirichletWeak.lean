import SharpOriginalGlobalHolder
import ProjectionClassicalHarmonicUniqueness
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal

namespace RadialPower.SharpSchauder

open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem classical_dirichlet_isH01Poisson {Omega : Set E}
    (hO : IsOpen Omega) (hb : Bornology.IsBounded Omega)
    (hgraph : ∀ x ∈ frontier Omega, C4GraphBoundaryAt Omega x)
    {u f : E → ℝ} (hu : ContDiffOn ℝ 2 u (closure Omega))
    (hz : EqOn u (fun _ => 0) (frontier Omega))
    {alpha K : ℝ≥0} (ha : 0 < alpha) (ha1 : alpha < 1)
    (hf : HolderOnWith K alpha f (closure Omega))
    (heq : EqOn (fun x => -Laplacian.laplacian u x) f Omega) :
    IsH01Poisson Omega f u := by
  classical
  have hfc : ContinuousOn f (closure Omega) := hf.continuousOn ha
  let datum := closedContinuousDatum hb f hfc
  obtain ⟨C, hC, hsolve⟩ := closed_datum_dirichlet_C1 hO hb hgraph
  obtain ⟨P, hPC, hPE, hPzero, hPbound⟩ := hsolve datum
  have hExt : EqOn (closedDatumExtension datum) f (closure Omega) :=
    closedDatumExtension_datum_eqOn hb f hfc
  have hP : IsH01Poisson Omega f P :=
    isH01Poisson_source_congr hO hPE (hExt.mono subset_closure)
  obtain ⟨A, hA, hHolder⟩ :=
    original_poisson_global_holder_on hO hb hgraph hfc hPC hP hPzero ha ha1 hf
  have hPC2 : ContDiffOn ℝ 2 P (closure Omega) := hHolder.1
  have huO : ContDiffOn ℝ 2 u Omega := hu.mono subset_closure
  have hPO : ContDiffOn ℝ 2 P Omega := hPC2.mono subset_closure
  have hpoint : ∀ x ∈ Omega, -Laplacian.laplacian P x = f x := by
    intro x hx
    exact (poisson_pointwise_of_C2_representative hO
      (hfc.mono subset_closure) hP hPO EventuallyEq.rfl x hx).1
  have hdiff : ContDiffOn ℝ 2 (u - P) Omega := huO.sub hPO
  have hLap : ∀ x ∈ Omega, Laplacian.laplacian (u - P) x = 0 := by
    intro x hx
    have hux := (huO x hx).contDiffAt (hO.mem_nhds hx)
    have hPx := (hPO x hx).contDiffAt (hO.mem_nhds hx)
    have hsub :
        Laplacian.laplacian (u - P) x =
          Laplacian.laplacian u x - Laplacian.laplacian P x := by
      exact hux.laplacian_sub hPx
    rw [hsub]
    have heu := heq hx
    have heP := hpoint x hx
    change -Laplacian.laplacian u x = f x at heu
    linarith
  have hharm : HarmonicOnNhd (u - P) Omega := by
    intro x hx
    refine ⟨(hdiff x hx).contDiffAt (hO.mem_nhds hx), ?_⟩
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hLap y hy
  have hzeroH : HarmonicOnNhd (fun _ : E => (0 : ℝ)) Omega := by
    intro x hx
    constructor
    · exact contDiffAt_const
    · simp
  have hboundary : EqOn (u - P) (fun _ => 0) (frontier Omega) := by
    intro x hx
    change u x - P x = 0
    rw [hz hx, hPzero hx, sub_self]
  have hequal : EqOn (u - P) (fun _ => 0) (closure Omega) :=
    harmonic_unique_on_closure hO hb
      (hu.continuousOn.sub hPC2.continuousOn)
      continuousOn_const hharm hzeroH hboundary
  have hPu : EqOn P u (closure Omega) := by
    intro x hx
    have h := hequal hx
    change u x - P x = 0 at h
    exact (sub_eq_zero.mp h).symm
  apply hP.congr_ae
  exact (ae_restrict_iff' hO.measurableSet).mpr
    (ae_of_all _ (fun x hx => hPu (subset_closure hx)))

end RadialPower.SharpSchauder
