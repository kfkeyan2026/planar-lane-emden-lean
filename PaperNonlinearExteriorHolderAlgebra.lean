import PaperNonlinearExteriorSchauder
import LinearCutoffCommutatorBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

theorem clm_pair_difference_bound {L M : E→L[ℝ] ℝ} {a b : E}
    {A B h : ℝ} (hA : 0≤A) (_hB : 0≤B) (hh : 0≤h)
    (_hL : ‖L‖≤A) (hM : ‖M‖≤A) (ha : ‖a‖≤B) (_hb : ‖b‖≤B)
    (hLM : ‖L-M‖≤A*h) (hab : ‖a-b‖≤B*h) :
    |L a-M b|≤2*A*B*h := by
  have he : L a-M b=(L-M) a+M (a-b) := by simp
  have h1 : |(L-M) a|≤(A*h)*B := by
    simpa only [Real.norm_eq_abs] using ((L-M).le_opNorm a).trans
      (mul_le_mul hLM ha (norm_nonneg a) (mul_nonneg hA hh))
  have h2 : |M (a-b)|≤A*(B*h) := by
    simpa only [Real.norm_eq_abs] using (M.le_opNorm (a-b)).trans
      (mul_le_mul hM hab (norm_nonneg _) hA)
  rw [he]
  have ht:=abs_add_le ((L-M) a) (M (a-b))
  nlinarith only [h1,h2,ht]

theorem scalar_pair_difference_bound {a b c d A B h : ℝ}
    (hA : 0≤A) (_hB : 0≤B) (hh : 0≤h)
    (_ha : |a|≤A) (hb : |b|≤A) (hc : |c|≤B) (_hd : |d|≤B)
    (hab : |a-b|≤A*h) (hcd : |c-d|≤B*h) :
    |a*c-b*d|≤2*A*B*h := by
  have he : a*c-b*d=(a-b)*c+b*(c-d) := by ring
  have h1 := mul_le_mul hab hc (abs_nonneg c) (mul_nonneg hA hh)
  have h2 := mul_le_mul hb hcd (abs_nonneg (c-d)) hA
  rw [he]
  have ht:=abs_add_le ((a-b)*c) (b*(c-d))
  simp only [abs_mul] at ht
  nlinarith only [h1,h2,ht]

/-- A compactly supported expression is globally Holder once a fixed
neighborhood of its support has a quantitative Holder bound. The estimate
also applies to restrictions to a nonconvex closed domain. -/
theorem supported_holder_from_neighborhood {X : Type*} [MetricSpace X]
    {S T V : Set X} {f : X→ℝ} {d α A B : ℝ}
    (hd : 0<d) (hα : 0≤α) (hA : 0≤A) (hB : 0≤B)
    (hzero : ∀x∈V,x∉S→f x=0)
    (hneigh : ∀x∈S,∀y∈V,dist x y≤d→y∈T)
    (hST : S∩V⊆T)
    (hb : ∀x∈T∩V,|f x|≤A)
    (hh : ∀x∈T∩V,∀y∈T∩V,|f x-f y|≤B*dist x y^α) :
    (∀x∈V,|f x|≤A) ∧
    ∀x∈V,∀y∈V,|f x-f y|≤(B+2*A/d^α)*dist x y^α := by
  have hdp : 0<d^α := Real.rpow_pos_of_pos hd _
  have hbound (x:X) (hx:x∈V) : |f x|≤A := by
    by_cases hs:x∈S
    · exact hb x ⟨hST ⟨hs,hx⟩,hx⟩
    · rw [hzero x hx hs,abs_zero]; exact hA
  have hlocal (x:X) (hx:x∈V) (hs:x∈S) (y:X) (hy:y∈V) (hdxy:dist x y≤d) :
      |f x-f y|≤(B+2*A/d^α)*dist x y^α := by
    have ht := hh x ⟨hST ⟨hs,hx⟩,hx⟩ y ⟨hneigh x hs y hy hdxy,hy⟩
    exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg dist_nonneg _))
  refine ⟨hbound,?_⟩
  intro x hx y hy
  by_cases hnear:dist x y≤d
  · by_cases hsx:x∈S
    · exact hlocal x hx hsx y hy hnear
    · by_cases hsy:y∈S
      · simpa only [abs_sub_comm,dist_comm] using hlocal y hy hsy x hx (by simpa [dist_comm] using hnear)
      · rw [hzero x hx hsx,hzero y hy hsy,sub_self,abs_zero]
        positivity
  · have hp : d^α≤dist x y^α := Real.rpow_le_rpow hd.le (le_of_not_ge hnear) hα
    have hratio : 2*A≤(2*A/d^α)*dist x y^α := by
      have hh := mul_le_mul_of_nonneg_left hp (show 0≤2*A/d^α by positivity)
      rwa [div_mul_cancel₀ _ hdp.ne'] at hh
    have ht := (abs_sub (f x) (f y)).trans (add_le_add (hbound x hx) (hbound y hy))
    have hpos : 0≤B*dist x y^α := mul_nonneg hB (Real.rpow_nonneg dist_nonneg _)
    nlinarith only [hratio,ht,hpos]

end PlanarArxiv.Construction
