import LinearCoreLogMajorant
import PaperResidualActualLocalPotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.LinearInverse
open Set Filter Metric MeasureTheory
open scoped BigOperators
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Geometric Matching MatchingGreen ProjectionWeak ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual projected potentials have the original core logarithmic tail.
The already-proved local nonlinear bound gives the stronger estimate with
no exterior error; adding that nonnegative error recovers the printed bound. -/
theorem uniform_actual_core_log_tail {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→
      ∀hp:1<p,∀hq:1<κ*p,∀ξ:Fin N→E,∀z:Fin N→ℝ×ℝ,
      (∀j,|(z j).1|≤H ∧ |(z j).2|≤H)→∀RU RV:Fin N→E→ℝ,
      ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV→
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ z=0→
      ∀i:Fin N,ball (ξ i) (3*ρ)⊆Ω→
      (∀x∈ball (ξ i) (3*ρ),|actualErrorU hΩ hb hgraph p κ ξ z i x|+
        |actualErrorV hΩ hb hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖)→
      (∀x∈ball (ξ i) (3*ρ),|localRemainderU hΩ hb hgraph p κ hp hq ξ z RU i x|+
        |localRemainderV hΩ hb hgraph p κ hp hq ξ z RV i x|≤
          Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p)→
      let δ:=Real.exp (-(p*concentrationRate κ+(z i).1))
      let q:=fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x+
        projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x
      IntegrableOn (fun x=>(1+|Real.log (‖x-ξ i‖/δ)|)*q x) (ball (ξ i) (3*ρ)) ∧
      ∀R:ℝ,2≤R→
        (∫x in ball (ξ i) (3*ρ) \ ball (ξ i) (R*δ),(1+|Real.log (‖x-ξ i‖/δ)|)*q x)≤
          C*R^(2-m)*(1+Real.log R) := by
  obtain ⟨P,A,hP,hA,hpot⟩:=uniform_actual_local_potential (n:=N) hΩ hb hgraph hJ hk₀ hk hm
    (show 0≤3*ρ by positivity) hH hCg hCr
  obtain ⟨C,hC,hlog⟩:=core_log_majorant_tail hm
  refine ⟨P,A*C,hP,mul_pos hA hC,?_⟩
  intro p κ hpP hκ hp hq ξ z hz RU RV hspec hmatch i hi herr hrem
  dsimp only
  let δ:=Real.exp (-(p*concentrationRate κ+(z i).1))
  let q:=fun x:E=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x+
    projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x
  have hδ:0<δ := Real.exp_pos _
  have hCU:ContinuousOn (fun x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ z RU j x) (closure Ω) :=
    continuousOn_finsetSum _ (fun j _=>(hspec j).2.2.1.continuousOn)
  have hCV:ContinuousOn (fun x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ z RV j x) (closure Ω) :=
    continuousOn_finsetSum _ (fun j _=>(hspec j).2.2.2.1.continuousOn)
  have hqc:ContinuousOn q (ball (ξ i) (3*ρ)) :=
    (((hCV.rpow_const (fun _ _=>Or.inr (by linarith))).const_mul p).add
      ((hCU.rpow_const (fun _ _=>Or.inr (by linarith))).const_mul (κ*p))).mono
      (hi.trans subset_closure)
  have hbound:∀x∈ball (ξ i) (3*ρ),0≤q x ∧ q x≤A*((1/δ^2)*(1+‖x-ξ i‖/δ)^(-m)) := by
    intro x hx
    have hn:=actual_projected_sums_nonnegative hΩ hb hgraph p κ hp hq ξ z RU RV hspec x (subset_closure (hi hx))
    have hnon:0≤q x := add_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg hn.2.1 _))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hn.1 _))
    have hh:δ^2*q x≤A*(1+‖x-ξ i‖/δ)^(-m) := by
      simpa only [δ,q,projectedPotentialU,projectedPotentialV,div_eq_mul_inv,mul_comm (‖x-ξ i‖)] using
        ((hpot p κ hpP hκ).2.2 hp hq ξ z hz RU RV hspec hmatch i x (hi hx) hx (herr x hx) (hrem x hx)).2
    refine ⟨hnon,?_⟩
    calc
      _ ≤ (A*(1+‖x-ξ i‖/δ)^(-m))/δ^2 := (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by nlinarith only [hh])
      _ = _ := by ring
  obtain ⟨hI,hT⟩:=hlog δ hδ (ξ i) (3*ρ) A hA.le q hqc hbound
  exact ⟨hI,fun R hR=>hT R (by linarith)⟩

end PlanarArxiv.Construction
