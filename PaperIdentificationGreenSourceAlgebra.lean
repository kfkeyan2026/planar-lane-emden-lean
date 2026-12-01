import PaperIdentificationGreenCorePartition
import PaperClassicalGreenIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

theorem continuous_source_kernel_integrable (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {f:Plane→ℝ} (hf:ContinuousOn f (closure D.region)) (x:Plane) :
    IntegrableOn (fun z=>K D hg (x,z)*f z) D.region := by
  have hf2:=ClassicalH01.continuous_closed_memLp D hf (2:ENNReal)
  have hk:MemLp (fun z=>K D hg (x,z)) (2:ENNReal) (volume.restrict D.region):=by
    simpa only [ENNReal.ofReal_ofNat] using (uniform_rows D hg 2 (by norm_num)).memLp x
  exact hk.integrable_mul hf2

theorem potential_indicator_continuous_sub (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {f g:Plane→ℝ} (hf:ContinuousOn f (closure D.region)) (hgc:ContinuousOn g (closure D.region))
    {S:Set Plane} (hS:MeasurableSet S) (x:Plane) :
    potential D hg (fun z=>S.indicator f z-g z) x=
      potential D hg (S.indicator f) x-potential D hg g x := by
  have hfi:=continuous_source_kernel_integrable D hg hf x
  have hgi:=continuous_source_kernel_integrable D hg hgc x
  have he:(fun z=>K D hg (x,z)*S.indicator f z)=S.indicator (fun z=>K D hg (x,z)*f z):=by
    funext z
    by_cases hz:z∈S <;> simp [hz]
  have hi:IntegrableOn (fun z=>K D hg (x,z)*S.indicator f z) D.region:=by
    rw [he]
    exact hfi.indicator hS
  simp only [potential,mul_sub]
  exact integral_sub hi hgi

theorem potential_indicator_eq_core (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (f:Plane→ℝ) {S:Set Plane} (hS:MeasurableSet S) (hsub:S⊆D.region) (x:Plane) :
    potential D hg (S.indicator f) x=∫z in S,K D hg (x,z)*f z := by
  have he:(fun z=>K D hg (x,z)*S.indicator f z)=S.indicator (fun z=>K D hg (x,z)*f z):=by
    funext z
    by_cases hz:z∈S <;> simp [hz]
  rw [potential,he,integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hsub]

theorem potential_indicator_eq_core_green (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (f:Plane→ℝ) {S:Set Plane} (hS:MeasurableSet S) (hsub:S⊆D.region)
    {x:Plane} (hx:x∈D.region) :
    potential D hg (S.indicator f) x=∫z in S,Perron.green D hg x z*f z := by
  rw [potential_indicator_eq_core D hg f hS hsub x]
  apply integral_congr_ae
  exact ((ae_restrict_of_ae_restrict_of_subset hsub (kernel_row_eq_green D hg x hx))).mono
    (fun z hz=>congrArg (fun t=>t*f z) hz)

end PlanarArxiv.Multicore
