import PaperResidualExteriorGreen
import ResidualExteriorCoefficients
import PaperResidualExteriorProjection
import PaperActualProjectedPotentialC1

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open scoped NNReal
open Set Metric
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem outer_pair_value_bound {u v a b g D A M p : ℝ}
    (hp : 0<p) (hA : 0≤A)
    (he : |u-a*g|+|v-b*g|≤D/p) (hc : |a|+|b|≤A/p) (hg : |g|≤M) :
    |u|+|v|≤(D+A*M)/p := by
  have hu : |u|≤|u-a*g|+|a| * |g| := by
    simpa only [sub_add_cancel,abs_mul] using abs_add_le (u-a*g) (a*g)
  have hv : |v|≤|v-b*g|+|b| * |g| := by
    simpa only [sub_add_cancel,abs_mul] using abs_add_le (v-b*g) (b*g)
  have hprod : (|a|+|b|)*|g|≤(A/p)*M :=
    mul_le_mul hc hg (abs_nonneg _) (div_nonneg hA hp.le)
  calc
    _ ≤ D/p+(A/p)*M := by nlinarith
    _ = _ := by ring

/-- For the same actual classical projected sums used in the local
expansion, the entire exterior of the fixed core balls in the original
closure has a common C/p bound. Neither a Green bound nor smallness of the
projected sums is an input: both follow from the actual canonical Green
family, finite radial masses, amplitudes, and genuine projection uniqueness.
The constants precede all physical and configuration parameters. -/
theorem uniform_actual_projected_sums_exterior {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hm : 2 < m) (hρ : 0<ρ) (hE : 0≤E)
    {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K, ∀ i, ball (ξ i) (4*ρ)⊆Ω) :
    ∃ P C : ℝ, 0<P ∧ 0<C ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      2<p ∧ 2<κ*p ∧ ∀ hp : 1<p, ∀ hq : 1<κ*p,
      ∀ ξ∈K, ∀ z : Fin n→ℝ×ℝ, ∀ RU RV : Fin n→Plane→ℝ,
      (∀ i, |(z i).1|≤E ∧ |(z i).2|≤E) →
      (∀ i,
        IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ z i x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
        IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω) ∧
        EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (fun _=>0) (frontier Ω) ∧
        EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (fun _=>0) (frontier Ω)) →
      ∀ x∈closure Ω, (∀ i, ρ≤‖x-ξ i‖) →
        0≤∑i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x ∧
        0≤∑i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x ∧
        |∑i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
          |∑i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x|≤C/p := by
  obtain ⟨M,hM,hgreen⟩ := canonical_green_configuration_exterior_bound hΩ hΩb hgraph hK hρ hinside
  obtain ⟨P₁,D,hP₁,hD,houter⟩ := uniform_same_projection_outer_estimate
    (n:=n) hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE
  obtain ⟨P₂,A,hP₂,hA,hcoef⟩ := uniform_matched_outer_coefficients hJ hk₀ hk hE
  refine ⟨max P₁ P₂,(n:ℝ)*(D+A*M)+1,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hp hκ
  have hp₁ : P₁≤p := (le_max_left _ _).trans hp
  have hp₂ : P₂≤p := (le_max_right _ _).trans hp
  have hp0 : 0<p := hP₁.trans_le hp₁
  have ho := houter p κ hp₁ hκ
  have hc := hcoef p κ hp₂ hκ
  refine ⟨ho.1,ho.2.1,?_⟩
  intro hpp hqp ξ hξ z RU RV hz hspec x hx haway
  have hnon := actual_projected_sums_nonnegative hΩ hΩb hgraph p κ hpp hqp ξ z RU RV hspec x hx
  refine ⟨hnon.1,hnon.2.1,?_⟩
  have heps := concentration_error_factor_le_one hp0 (hk₀.trans_le hκ.1) (by linarith : 0 ≤ m-2)
  have hpair (i : Fin n) :
      |matchedProjectionU hΩ hΩb hgraph p κ hpp hqp ξ z RU i x|+
      |matchedProjectionV hΩ hΩb hgraph p κ hpp hqp ξ z RV i x|≤(D+A*M)/p := by
    apply outer_pair_value_bound hp0 hA.le
      ((ho.2.2 hpp hqp ξ z RU RV hz (hinside ξ hξ)
        (fun j => ⟨(hspec j).1,(hspec j).2.1,(hspec j).2.2.1,(hspec j).2.2.2.1⟩)
        i x hx (haway i)).trans ?_)
      (hc.2.2 hpp hqp (z i).1 (z i).2 (hz i).1 (hz i).2)
      (hgreen ξ hξ i x hx (haway i))
    exact div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left heps hD.le) hp0.le
  calc
    _ ≤ (∑i,|matchedProjectionU hΩ hΩb hgraph p κ hpp hqp ξ z RU i x|)+
        ∑i,|matchedProjectionV hΩ hΩb hgraph p κ hpp hqp ξ z RV i x| :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑i, (|matchedProjectionU hΩ hΩb hgraph p κ hpp hqp ξ z RU i x|+
        |matchedProjectionV hΩ hΩb hgraph p κ hpp hqp ξ z RV i x|) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑_i : Fin n, (D+A*M)/p := Finset.sum_le_sum (fun i _=>hpair i)
    _ = ((n:ℝ)*(D+A*M))/p := by simp [div_eq_mul_inv]; ring
    _ ≤ ((n:ℝ)*(D+A*M)+1)/p := div_le_div_of_nonneg_right (by linarith) hp0.le

end PlanarArxiv.Construction
