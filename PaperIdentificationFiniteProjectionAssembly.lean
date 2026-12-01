import PaperIdentificationCoreAssembly

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary GreenOperator
local notation "Plane" => PlanarPDE.Plane

theorem finite_projection_sum_error {ι:Type*} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (F:Finset ι) (ξ:ι→Plane) (R:ℝ)
    (hinside:∀i∈F,ball (ξ i) R⊆D.region)
    (hsep:∀i∈F,∀j∈F,i≠j→Disjoint (ball (ξ i) R) (ball (ξ j) R))
    (f g:Plane→ℝ) (hf:ContinuousOn f (closure D.region))
    (hgc:ContinuousOn g (closure D.region)) (a b:ι→Plane→ℝ)
    (B T:ℝ) (hB:0≤B) (hT:0≤T)
    (hc:∀x:Plane,∑i∈F,(|potential D hg ((ball (ξ i) R).indicator f) x-potential D hg (a i) x|+
      |potential D hg ((ball (ξ i) R).indicator g) x-potential D hg (b i) x|)≤B)
    (ht:∀x∈D.region,
      |∫z in D.region\⋃i∈F,ball (ξ i) R,Perron.green D hg x z*f z|+
      |∫z in D.region\⋃i∈F,ball (ξ i) R,Perron.green D hg x z*g z|≤T) :
    ∀x:Plane,|potential D hg f x-∑i∈F,potential D hg (a i) x|+
      |potential D hg g x-∑i∈F,potential D hg (b i) x|≤B+T := by
  classical
  intro x
  by_cases hx:x∈D.region
  · have hU:=(actual_green_finite_core_partition D hg hf hx F ξ R hinside hsep).2.2
    have hV:=(actual_green_finite_core_partition D hg hgc hx F ξ R hinside hsep).2.2
    have hU':potential D hg f x=(∑i∈F,potential D hg ((ball (ξ i) R).indicator f) x)+
        ∫z in D.region\⋃i∈F,ball (ξ i) R,Perron.green D hg x z*f z:=by
      rw [hU]
      congr 1
      exact Finset.sum_congr rfl (fun i hi=>
        (potential_indicator_eq_core_green D hg f measurableSet_ball (hinside i hi) hx).symm)
    have hV':potential D hg g x=(∑i∈F,potential D hg ((ball (ξ i) R).indicator g) x)+
        ∫z in D.region\⋃i∈F,ball (ξ i) R,Perron.green D hg x z*g z:=by
      rw [hV]
      congr 1
      exact Finset.sum_congr rfl (fun i hi=>
        (potential_indicator_eq_core_green D hg g measurableSet_ball (hinside i hi) hx).symm)
    have hh:=finite_pair_finset_row_error F
      (fun i=>potential D hg ((ball (ξ i) R).indicator f) x)
      (fun i=>potential D hg ((ball (ξ i) R).indicator g) x)
      (fun i=>potential D hg (a i) x)
      (fun i=>potential D hg (b i) x)
      (∫z in D.region\⋃i∈F,ball (ξ i) R,Perron.green D hg x z*f z)
      (∫z in D.region\⋃i∈F,ball (ξ i) R,Perron.green D hg x z*g z)
      (potential D hg f x) (potential D hg g x)
      hU' hV'
    exact hh.trans (add_le_add (hc x) (ht x hx))
  · simp only [green_potential_zero_outside D hg _ hx,Finset.sum_const_zero,sub_zero,abs_zero,zero_add]
    exact add_nonneg hB hT

end PlanarArxiv.Multicore
