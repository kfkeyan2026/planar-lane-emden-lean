import PaperIdentificationGreenCorePartition
import PaperGreenRemainder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

theorem restricted_green_sup_estimate (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃C>0,∀S:Set Plane,MeasurableSet S→S⊆D.region→∀f:Plane→ℝ,
      AEStronglyMeasurable f (volume.restrict D.region)→∀M:ℝ,0≤M→
      (∀z∈S,|f z|≤M)→∀x∈D.region,|∫z in S,Perron.green D hg x z*f z|≤C*M := by
  obtain ⟨C,hC,hbound⟩:=bounded_source_potential_estimate D hg
  refine ⟨C,hC,?_⟩
  intro S hS hSD f hf M hM hsup x hx
  have hfb:∀ᵐz ∂volume.restrict D.region,|S.indicator f z|≤M:=Eventually.of_forall (fun z=>by
    by_cases hz:z∈S
    · simpa only [indicator_of_mem hz] using hsup z hz
    · simpa only [indicator_of_notMem hz,abs_zero] using hM)
  have hh:=hbound (S.indicator f) (hf.indicator hS) M hM hfb x (subset_closure hx)
  have hid:(fun z=>K D hg (x,z)*S.indicator f z)=ᵐ[volume.restrict D.region]
      S.indicator (fun z=>Perron.green D hg x z*f z):=by
    filter_upwards [kernel_row_eq_green D hg x hx] with z hz
    by_cases hzS:z∈S
    · simp only [indicator_of_mem hzS,hz]
    · simp only [indicator_of_notMem hzS,mul_zero]
  have he:potential D hg (S.indicator f) x=∫z in S,Perron.green D hg x z*f z:=by
    change (∫z,K D hg (x,z)*S.indicator f z ∂volume.restrict D.region)=_
    rw [integral_congr_ae hid,integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hSD]
  rwa [he] at hh

end PlanarArxiv.Multicore
