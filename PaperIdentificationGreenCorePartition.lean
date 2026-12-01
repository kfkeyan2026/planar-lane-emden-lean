import PaperIdentificationPhysicalMoments
import PaperTransportPairingIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

theorem continuous_source_literal_green (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {f:Plane→ℝ} (hf:ContinuousOn f (closure D.region)) {x:Plane} (hx:x∈D.region) :
    IntegrableOn (fun z=>Perron.green D hg x z*f z) D.region ∧
      potential D hg f x=∫z in D.region,Perron.green D hg x z*f z := by
  have hf2:=ClassicalH01.continuous_closed_memLp D hf (2:ENNReal)
  have hk:MemLp (fun z=>K D hg (x,z)) (2:ENNReal) (volume.restrict D.region):=by
    simpa only [ENNReal.ofReal_ofNat] using (uniform_rows D hg 2 (by norm_num)).memLp x
  have he:(fun z=>K D hg (x,z)*f z)=ᵐ[volume.restrict D.region]
      (fun z=>Perron.green D hg x z*f z):=
    (kernel_row_eq_green D hg x hx).mono (fun z hz=>congrArg (fun t=>t*f z) hz)
  exact ⟨(hk.integrable_mul hf2).congr he,integral_congr_ae he⟩

/-- Exact finite-core partition of the actual Green integral. Each
singular row and every restricted integral are genuine Lebesgue integrals. -/
theorem actual_green_finite_core_partition {ι:Type*} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {f:Plane→ℝ} (hf:ContinuousOn f (closure D.region)) {x:Plane} (hx:x∈D.region)
    (F:Finset ι) (ξ:ι→Plane) (R:ℝ)
    (hinside:∀i∈F,ball (ξ i) R⊆D.region)
    (hsep:∀i∈F,∀j∈F,i≠j→Disjoint (ball (ξ i) R) (ball (ξ j) R)) :
    (∀i∈F,IntegrableOn (fun z=>Perron.green D hg x z*f z) (ball (ξ i) R)) ∧
    IntegrableOn (fun z=>Perron.green D hg x z*f z) (D.region\⋃i∈F,ball (ξ i) R) ∧
    potential D hg f x=(∑i∈F,∫z in ball (ξ i) R,Perron.green D hg x z*f z)+
      ∫z in D.region\⋃i∈F,ball (ξ i) R,Perron.green D hg x z*f z := by
  classical
  obtain ⟨hi,hpot⟩:=continuous_source_literal_green D hg hf hx
  have hcore (i:ι) (hiF:i∈F):IntegrableOn (fun z=>Perron.green D hg x z*f z) (ball (ξ i) R):=
    hi.mono_set (hinside i hiF)
  have hU:(⋃i∈F,ball (ξ i) R)⊆D.region:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    obtain ⟨hiF,hz⟩:=mem_iUnion.mp hi
    exact hinside i hiF hz
  have hUm:MeasurableSet (⋃i∈F,ball (ξ i) R):=
    Finset.measurableSet_biUnion F (fun i _=>measurableSet_ball)
  have hsum:=integral_biUnion_finset F (fun i _=>measurableSet_ball)
    (fun i hi j hj hij=>hsep i hi j hj hij) hcore
  have hs:=integral_inter_add_sdiff (s:=D.region) (t:=⋃i∈F,ball (ξ i) R) hUm hi
  rw [inter_eq_right.mpr hU,hsum] at hs
  exact ⟨hcore,hi.mono_set sdiff_subset,hpot.trans hs.symm⟩

end PlanarArxiv.Multicore
