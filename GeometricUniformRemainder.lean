import GeometricMatchedIdentity
import GeometricProjectionSupply
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace RadialPower.Geometric
open Matching ProjectionCell MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Original open four-radius balls suffice for both local inclusion and
the genuine positive-distance hypotheses of every other-bubble estimate. -/
theorem separated_local_ball {n : ℕ} {Ω : Set Plane} {ρ:ℝ} (hρ:0<ρ)
    (ξ:Fin n→Plane) (hball:∀i,Metric.ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (Metric.ball (ξ i) (4*ρ)) (Metric.ball (ξ j) (4*ρ)))
    (i:Fin n) {x:Plane} (hx:x∈Metric.ball (ξ i) (3*ρ)) :
    x∈closure Ω ∧ ∀j∈Finset.univ.erase i,ρ≤‖x-ξ j‖ := by
  have hxi:x∈Metric.ball (ξ i) (4*ρ) :=
    (Metric.ball_subset_ball (by linarith)) hx
  refine ⟨subset_closure (hball i hxi),?_⟩
  intro j hj
  have hij:i≠j:=Ne.symm (Finset.mem_erase.mp hj).1
  have hout:x∉Metric.ball (ξ j) (4*ρ) :=
    fun hxj=>Set.disjoint_left.mp (hsep i j hij) hxi hxj
  have hh:4*ρ≤‖x-ξ j‖:=by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hout
  linarith

/-- The actual local matched expansion and its common finite-sum remainder
bound. The profiles are the unique original IVP solutions; the displayed
projected functions satisfy the actual all-H01 Poisson equations. The only
matching input is the already proved literal matching system equal to zero. -/
theorem uniform_actual_local_remainder {n : ℕ} {Ω : Set Plane}
    (hΩ:IsOpen Ω) (hΩb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ E:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀)
    (hk:k₀≤k₁) (hm:2 < m) (hρ:0<ρ) (hE:0≤E) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
      2<p ∧ 2<κ*p ∧ ∀hp:1<p,∀hq:1<κ*p,
      ∀ξ:Fin n→Plane,∀z:Fin n→ℝ×ℝ,
      (∀i,|(z i).1|≤E ∧ |(z i).2|≤E) →
      (∀i,Metric.ball (ξ i) (4*ρ)⊆Ω) →
      (∀i j,i≠j→Disjoint (Metric.ball (ξ i) (4*ρ)) (Metric.ball (ξ j) (4*ρ))) →
      matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
        (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ z=0 →
      ∃RU RV:Fin n→Plane→ℝ,
        (∀i,IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ z i x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
          IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i)) ∧
        ∀i x,x∈Metric.ball (ξ i) (3*ρ) →
          (∑j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)=
            matchedCellU p κ hp hq ξ z i x+
              (amplitudeU p (κ*p) (p*concentrationRate κ+(z i).1)/(κ*p))*
                actualErrorU hΩ hΩb hgraph p κ ξ z i x+
              localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x ∧
          (∑j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)=
            matchedCellV p κ hp hq ξ z i x+
              (amplitudeV p (κ*p) (p*concentrationRate κ+(z i).1)/p)*
                actualErrorV hΩ hΩb hgraph p κ ξ z i x+
              localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x ∧
          |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
            |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x|≤
              C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₁,C,D,hP₁,hC,hD,hsupply⟩ := uniform_projection_value_supply
    hΩ hΩb hgraph hJ hk₀ hk hm (show 0<4*ρ by positivity) hρ hE
  obtain ⟨P₂,hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₁ P₂,C+n*D,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hp hκ
  have hp₁:P₁≤p:=(le_max_left _ _).trans hp
  have hp₂:P₂≤p:=(le_max_right _ _).trans hp
  have hp0:0<p:=hP₁.trans_le hp₁
  have hs₀:massRatioParameter globalSolution κ∈Icc l u:=
    ⟨(hJ.contains κ hκ).1.le,(hJ.contains κ hκ).2.le⟩
  have hbase:=hsupply p κ _ 0 hp₁ hκ hs₀ (by simpa using hE)
  refine ⟨hbase.1,hbase.2.1,?_⟩
  intro hpp hqp ξ z hz hball hsep hmatch
  have hex (j:Fin n) := (hsupply p κ _ (z j).1 hp₁ hκ
    (hshift p κ (z j).2 hp₂ hκ (hz j).2) (hz j).1).2.2
    (matchedProfile p κ (z j).2 hpp hqp) (ξ j) (hball j)
  choose RU RV hPU hPV hown hother using hex
  refine ⟨RU,RV,?_,?_⟩
  · intro i
    constructor
    · convert! hPU i using 1
    · convert! hPV i using 1
  · intro i x hx
    have hd:=separated_local_ball hρ ξ hball hsep i hx
    have he:=actual_matched_sum_identity hΩ hΩb hgraph p κ hpp hqp ξ z RU RV hmatch i x
    refine ⟨he.1,he.2,?_⟩
    have hh:=finite_remainder_pair_bound i hD.le
      (show 0≤(Real.exp (-(p*concentrationRate κ)))^(m-2)/p by positivity)
      (fun j=>matchedProjectionU hΩ hΩb hgraph p κ hpp hqp ξ z RU j x-
        (2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1)*
          massA (matchedProfile p κ (z j).2 hpp hqp)/(κ*p))*canonicalGreen hΩ hΩb hgraph (x,ξ j))
      (fun j=>matchedProjectionV hΩ hΩb hgraph p κ hpp hqp ξ z RV j x-
        (2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1)*
          massB (matchedProfile p κ (z j).2 hpp hqp)/p)*canonicalGreen hΩ hΩb hgraph (x,ξ j))
      (fun j=>RU j x) (fun j=>RV j x)
      (by simpa only [mul_div_assoc] using hown i x hd.1)
      (by
        intro j hj
        simpa only [matchedProjectionU,matchedProjectionV,mul_div_assoc] using
          hother j x hd.1 (hd.2 j hj))
    simpa only [localRemainderU,localRemainderV,mul_div_assoc] using hh

end RadialPower.Geometric

