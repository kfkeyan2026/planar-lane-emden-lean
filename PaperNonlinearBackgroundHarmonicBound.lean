import PaperNonlinearBackgroundHarmonic
import LinearMatchedCellsAnnulus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter Metric MeasureTheory InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

theorem harmonic_offsets_local_bound
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i:Fin N) (x:E) :
    |d.harmonicOffsetU x|+|d.harmonicOffsetV x| ≤
      (amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/(d.κ*d.p))*
        |actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x|+
      (amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/d.p)*
        |actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x|+
      |localRemainderU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x|+
      |localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x|+
      ∑j∈Finset.univ.erase i,(|matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x|+
        |matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x|) := by
  have hi := actual_matched_sum_identity hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z
    d.RU d.RV d.hmatch i x
  have sum_split (f:Fin N→ℝ) : ∑j,f j=(∑j∈Finset.univ.erase i,f j)+f i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have heU : d.harmonicOffsetU x=
      (amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/(d.κ*d.p))*
        actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x+
      localRemainderU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x-
      ∑j∈Finset.univ.erase i,matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x := by
    change (∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j x)-
      (∑j,matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x)=_
    rw [hi.1,sum_split]; ring
  have heV : d.harmonicOffsetV x=
      (amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/d.p)*
        actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x+
      localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x-
      ∑j∈Finset.univ.erase i,matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x := by
    change (∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j x)-
      (∑j,matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x)=_
    rw [hi.2,sum_split]; ring
  have aux (a e r:ℝ) (f:Fin N→ℝ) (ha:0≤a) :
      |a*e+r-∑j∈Finset.univ.erase i,f j|≤a*|e|+|r|+∑j∈Finset.univ.erase i,|f j| := by
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (by rw [abs_mul,abs_of_nonneg ha])) (Finset.abs_sum_le_sum_abs _ _))
  rw [heU,heV,Finset.sum_add_distrib]
  have hu := aux
    (amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/(d.κ*d.p))
    (actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x)
    (localRemainderU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x)
    (fun j=>matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x)
    (div_nonneg (Real.exp_pos _).le (by linarith [d.hq]))
  have hv := aux
    (amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/d.p)
    (actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x)
    (localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x)
    (fun j=>matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x)
    (div_nonneg (Real.exp_pos _).le (by linarith [d.hp]))
  linarith

/-- A uniform actual C0 bound for the harmonic projection offset, derived
from the original matched identity, original error bounds, and the values
of the other genuine physical cells. -/
theorem uniform_harmonic_offsets_bound {l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀i x,x∈ball (d.ξ i) (2*ρ)→|d.harmonicOffsetU x|+|d.harmonicOffsetV x|≤C/d.p := by
  obtain ⟨R,_hR,hradius⟩ := bounded_domain_uniform_radius hb
  obtain ⟨P₀,C₀,hP₀,hC₀,hcells⟩ := actual_matched_cells_annulus_values (R:=R) hJ hk₀ hk hm hρ hH
  obtain ⟨P₁,D,F,hP₁,_hD,hF,hamp⟩ := actual_amplitudes_uniform_prefactors hk₀ hk
    (show (0:ℝ)≤1/2 by norm_num) hH
  let C := 2*ρ*Cg*F+Cr+(N:ℝ)*C₀+1
  have hC:0<C := by dsimp [C]; positivity
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro d hd i x hx
  have hp₀ := (le_max_left P₀ P₁).trans hd
  have hp₁ := (le_max_right P₀ P₁).trans hd
  have hp0:0<d.p := by linarith [d.hp]
  have hx3:x∈ball (d.ξ i) (3*ρ) := ball_subset_ball (by linarith) hx
  have hdist := separated_local_ball hρ d.ξ (hinside d.ξ d.hξ) (hsep d.ξ d.hξ) i hx3
  have hcenter (j:Fin N):d.ξ j∈Ω := (hinside d.ξ d.hξ j) (mem_ball_self (by positivity))
  have hbother : ∑j∈Finset.univ.erase i,
      (|matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x|+
        |matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x|) ≤ (N:ℝ)*C₀/d.p := by
    calc
      _ ≤ ∑j∈Finset.univ.erase i,C₀/d.p := Finset.sum_le_sum (fun j hj=>
        (hcells d.p d.κ hp₀ d.hκ).2.2 d.hp d.hq (d.z j).2 (d.z j).1 (d.hz j).2
          (d.hz j).1 (d.ξ j) x (hdist.2 j hj) (hradius (d.ξ j) (hcenter j) x hdist.1))
      _ ≤ ∑j:Fin N,C₀/d.p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _=>by positivity)
      _ = _ := by simp; ring
  obtain ⟨_,_,_ha0,_hb0,_,_,haF,hbF⟩ := hamp d.p d.κ (concentrationRate d.κ) (d.z i).1
    hp₁ d.hκ (concentrationRate_compact_bounds hk₀ d.hκ).2.2 (d.hz i).1
  have herr := d.herr i x hx3
  have hxnorm:‖x-d.ξ i‖≤2*ρ := by simpa only [mem_ball,dist_eq_norm] using hx.le
  have herr2 : |actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x|+
      |actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x|≤Cg*(2*ρ) :=
    herr.trans (mul_le_mul_of_nonneg_left hxnorm hCg)
  have hu := mul_le_mul_of_nonneg_right haF (abs_nonneg (actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x))
  have hv := mul_le_mul_of_nonneg_right hbF (abs_nonneg (actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x))
  have hh := mul_le_mul_of_nonneg_left herr2 (div_pos hF hp0).le
  have heps := concentration_error_factor_le_one hp0 (hk₀.trans_le d.hκ.1) (by linarith : 0 ≤ m-2)
  have hrem := (d.hrem i x hx3).trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hCr heps) hp0.le)
  have hbase := d.harmonic_offsets_local_bound i x
  have htarget : (F/d.p)*(Cg*(2*ρ))+Cr/d.p+(N:ℝ)*C₀/d.p≤C/d.p := by
    dsimp [C]
    have hpos:0≤1/d.p := by positivity
    calc
      _ = (2*ρ*Cg*F+Cr+(N:ℝ)*C₀)/d.p := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hp0.le
  nlinarith only [hu,hv,hh,hrem,hbase,hbother,htarget]

end PlanarArxiv.Construction.ActualLinearBackground
