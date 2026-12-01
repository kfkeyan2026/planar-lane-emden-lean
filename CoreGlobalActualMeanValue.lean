import CoreGlobalMeanValueCalculus
import CoreGlobalActualPotentialTail
import NonlinearActualCorrection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
namespace RadialPower.CoreGlobal
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}

/-- The actual averaged first potential between the background and a candidate. -/
def candidatePotentialU (d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (V : E → ℝ) (x : E) : ℝ :=
  meanValuePotential d.p (d.sumV x) (V x-d.sumV x)

def candidatePotentialV (d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (U : E → ℝ) (x : E) : ℝ :=
  meanValuePotential (d.κ*d.p) (d.sumU x) (U x-d.sumU x)

/-- Interior classical equations give the literal coupled error equations.
No weak equation, coefficient estimate, or error regularity is assumed. -/
theorem actual_error_mean_value_equations
    (d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    {U V : E → ℝ}
    (hU2 : ContDiffOn ℝ 2 U Ω) (hV2 : ContDiffOn ℝ 2 V Ω)
    (hUc : ContinuousOn U (closure Ω)) (hVc : ContinuousOn V (closure Ω))
    (hU0 : EqOn U (fun _=>0) (frontier Ω)) (hV0 : EqOn V (fun _=>0) (frontier Ω))
    (hpos : ∀x∈Ω,0 < U x ∧ 0 < V x)
    (he : ∀x∈Ω,-Laplacian.laplacian U x=(V x)^d.p ∧
      -Laplacian.laplacian V x=(U x)^(d.κ*d.p)) :
    ContinuousOn (fun x=>U x-d.sumU x) (closure Ω) ∧
    ContinuousOn (fun x=>V x-d.sumV x) (closure Ω) ∧
    ContDiffOn ℝ 2 (fun x=>U x-d.sumU x) Ω ∧
    ContDiffOn ℝ 2 (fun x=>V x-d.sumV x) Ω ∧
    (∀x∈frontier Ω,U x-d.sumU x=0 ∧ V x-d.sumV x=0) ∧
    ContinuousOn (candidatePotentialU d V) (closure Ω) ∧
    ContinuousOn (candidatePotentialV d U) (closure Ω) ∧
    (∀x,0 ≤ candidatePotentialU d V x ∧ 0 ≤ candidatePotentialV d U x) ∧
    ∀x∈Ω,
      -Laplacian.laplacian (fun y=>U y-d.sumU y) x=
        candidatePotentialU d V x*(V x-d.sumV x)-d.residualU x ∧
      -Laplacian.laplacian (fun y=>V y-d.sumV y) x=
        candidatePotentialV d U x*(U x-d.sumU x)-d.residualV x := by
  classical
  have hBU2 : ContDiffOn ℝ 2 d.sumU (closure Ω) :=
    ContDiffOn.sum (fun j _=>(d.hspec j).2.2.1)
  have hBV2 : ContDiffOn ℝ 2 d.sumV (closure Ω) :=
    ContDiffOn.sum (fun j _=>(d.hspec j).2.2.2.1)
  have hBN := actual_projected_sums_nonnegative hΩ hb hg d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  refine ⟨hUc.sub d.sumU_continuous,hVc.sub d.sumV_continuous,
    hU2.sub (hBU2.mono subset_closure),hV2.sub (hBV2.mono subset_closure),?_,?_,?_,?_,?_⟩
  · intro x hx
    have hu : d.sumU x=0 := by
      exact Finset.sum_eq_zero (fun j _=>(d.hspec j).2.2.2.2.1 hx)
    have hv : d.sumV x=0 := by
      exact Finset.sum_eq_zero (fun j _=>(d.hspec j).2.2.2.2.2 hx)
    rw [hU0 hx,hV0 hx,hu,hv]
    exact ⟨sub_self 0,sub_self 0⟩
  · exact (meanValuePotential_continuous d.hp).comp_continuousOn
      (d.sumV_continuous.prodMk (hVc.sub d.sumV_continuous))
  · exact (meanValuePotential_continuous d.hq).comp_continuousOn
      (d.sumU_continuous.prodMk (hUc.sub d.sumU_continuous))
  · intro x
    exact ⟨meanValuePotential_nonneg d.hp _ _,meanValuePotential_nonneg d.hq _ _⟩
  · intro x hx
    have hmu := meanValuePotential_mul d.hp (d.sumV x) (V x-d.sumV x)
    have hmv := meanValuePotential_mul d.hq (d.sumU x) (U x-d.sumU x)
    have hnu : 0 ≤ d.sumU x := (hBN x (subset_closure hx)).1
    have hnv : 0 ≤ d.sumV x := (hBN x (subset_closure hx)).2.1
    rw [show d.sumV x+(V x-d.sumV x)=V x by ring,
      max_eq_left (hpos x hx).2.le,max_eq_left hnv] at hmu
    rw [show d.sumU x+(U x-d.sumU x)=U x by ring,
      max_eq_left (hpos x hx).1.le,max_eq_left hnu] at hmv
    have hru : d.residualU x = -Laplacian.laplacian d.sumU x-(d.sumV x)^d.p :=
      d.residual_eq_original.1 hx
    have hrv : d.residualV x = -Laplacian.laplacian d.sumV x-(d.sumU x)^(d.κ*d.p) :=
      d.residual_eq_original.2 hx
    constructor
    · have hl : Laplacian.laplacian (fun y=>U y-d.sumU y) x =
          Laplacian.laplacian U x-Laplacian.laplacian d.sumU x := by
        simpa only [Pi.sub_def] using (hU2.contDiffAt (hΩ.mem_nhds hx)).laplacian_sub
          ((hBU2.mono subset_closure).contDiffAt (hΩ.mem_nhds hx))
      rw [hl]
      change -(_-_) = meanValuePotential _ _ _*_ - _
      rw [hmu,hru]
      linarith [(he x hx).1]
    · have hl : Laplacian.laplacian (fun y=>V y-d.sumV y) x =
          Laplacian.laplacian V x-Laplacian.laplacian d.sumV x := by
        simpa only [Pi.sub_def] using (hV2.contDiffAt (hΩ.mem_nhds hx)).laplacian_sub
          ((hBV2.mono subset_closure).contDiffAt (hΩ.mem_nhds hx))
      rw [hl]
      change -(_-_) = meanValuePotential _ _ _*_ - _
      rw [hmv,hrv]
      linarith [(he x hx).2]

/-- The rough physical C0/p error gives the actual mean-value tail bound.
The common constants are chosen before the background and candidate. -/
theorem actual_mean_value_potential_tail
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {l u C₀ : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hC₀ : 0 ≤ C₀) (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀U V : E → ℝ,(∀x∈Ω,|U x-d.sumU x|+|V x-d.sumV x| ≤ C₀/d.p) →
      ∀x∈Ω,candidatePotentialU d V x+candidatePotentialV d U x ≤
        C*(∑j,potentialBubbleTail m (Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) (d.ξ j) x)+
          roughExteriorRemainder d.p ρ d.ξ x := by
  obtain ⟨P,C,hP,hC,htail⟩ := actual_rough_shifted_potential_tail
    hΩ hb hg hJ hk₀ hk hm hρ hH hCg hCr hC₀ hK hinside
  refine ⟨P,C,hP,hC,?_⟩
  intro d hd U V hrough x hx
  apply meanValuePotential_pair_le d.hp d.hq
  intro t ht
  apply htail d hd x hx
  · rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hrough x hx))
  · rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hrough x hx))

end RadialPower.CoreGlobal
