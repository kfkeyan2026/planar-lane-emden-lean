import PaperResidualLocalResidual
import PaperResidualExteriorActualPower
import ResidualActualTail
import PaperResidualProjectionIdentity
import ResidualWeightFacts
import GeometricUniformRemainder

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open scoped NNReal
open Set RadialShooting
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Matching ProjectionCell MatchingGreen Geometric ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem uniform_actual_residual_bound {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u σ η ρ E Cg Cr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hσ : 0 ≤ σ) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    (hρ : 0 < ρ) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, Metric.ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i≠j → Disjoint (Metric.ball (ξ i) (4*ρ)) (Metric.ball (ξ j) (4*ρ))) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → 2 ≤ p ∧ 2 ≤ κ*p ∧
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ ξ ∈ K, ∀ z : Fin n → ℝ×ℝ,
      (∀ j, |(z j).1| ≤ E ∧ |(z j).2| ≤ E) → ∀ RU RV : Fin n → Plane → ℝ,
      (∀ j,
        IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z j x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) ∧
        IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (closure Ω) ∧
        EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (fun _ => 0) (frontier Ω) ∧
        EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (fun _ => 0) (frontier Ω)) →
      matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
        (fun x y => canonicalGreen hΩ hΩb hgraph (x,y)) ξ z = 0 →
      (∀ i : Fin n, ∀ x ∈ Metric.ball (ξ i) (3*ρ),
        (|actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
          |actualErrorV hΩ hΩb hgraph p κ ξ z i x| ≤ Cg*‖x-ξ i‖) ∧
        (|localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
          |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x| ≤
            Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p)) →
      let w := residualWeight σ (fun j => Real.exp (-(p*concentrationRate κ+(z j).1))) ξ
      let f := projectedResidualU hΩ hΩb hgraph p κ hp hq ξ z RU RV
      let g := projectedResidualV hΩ hΩb hgraph p κ hp hq ξ z RU RV
      BddAbove ((fun x => |f x|/w x) '' Ω) ∧
      BddAbove ((fun x => |g x|/w x) '' Ω) ∧
      starGauge Ω w f+starGauge Ω w g ≤ C*(Real.exp (-(p*concentrationRate κ)))^η/p := by
  obtain ⟨P₁,A,hP₁,hA,hlocal⟩ := uniform_actual_local_residual (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm hσ hη hη1 hηm hρ hE hCg hCr
  obtain ⟨P₂,B,_hP₂,hB,htail⟩ := uniform_actual_source_subset_tail (n:=n) hJ hk₀ hk hm hE hρ
  obtain ⟨P₃,_hP₃,hexterior⟩ := uniform_actual_exterior_powers_potentials
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE hη.le hK hinside
  refine ⟨max P₁ (max P₂ P₃),2*(A+B+1),hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hpP
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₃ : P₃ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  obtain ⟨hp2,hq2,hl⟩ := hlocal p κ hp₁ hκ
  have hext := (hexterior p κ hp₃ hκ).2.2
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ hξ z hz RU RV hspec hmatch hgeom
  dsimp only
  let ε := Real.exp (-(p*concentrationRate κ))
  let w := residualWeight σ (fun j => Real.exp (-(p*concentrationRate κ+(z j).1))) ξ
  let f := projectedResidualU hΩ hΩb hgraph p κ hp hq ξ z RU RV
  let g := projectedResidualV hΩ hΩb hgraph p κ hp hq ξ z RU RV
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hε : 0 < ε := Real.exp_pos _
  have hlam : 0 ≤ concentrationRate κ := by dsimp [concentrationRate]; positivity
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow : ε^(m-2) ≤ ε^η := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hgain : 0 ≤ ε^η/p := by positivity
  have hw (x : Plane) : 1 ≤ w x :=
    (residualWeight_bounds σ _ ξ (fun _ => Real.exp_pos _) x).1
  have hbound (x : Plane) (hx : x ∈ Ω) : (|f x|+|g x|)/w x ≤ (A+B+1)*ε^η/p := by
    by_cases hcore : ∃ i, x ∈ Metric.ball (ξ i) (3*ρ)
    · obtain ⟨i,hi⟩ := hcore
      have hb := hl hp hq ξ z hz RU RV hspec hmatch (hinside ξ hξ) (hsep ξ hξ)
        i x hx hi (hgeom i x hi).1 (hgeom i x hi).2
      exact hb.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+B+1) (Real.rpow_nonneg hε.le η)) hp0.le)
    · have haway : ∀ i, ρ ≤ ‖x-ξ i‖ := by
        intro i
        have hh : ¬x ∈ Metric.ball (ξ i) (3*ρ) := fun hi => hcore ⟨i,hi⟩
        have hd : 3*ρ ≤ ‖x-ξ i‖ := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hh
        linarith
      have hs := htail p κ hp₂ hκ hp hq ξ z hz Finset.univ x (fun j _ => haway j)
      have hs' := hs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB.le) hp0.le)
      have he := (hext hp hq ξ hξ z RU RV hz hspec x (subset_closure hx) haway).2.2.1
      have he' := he.trans (epsilon_exp_remainder_le_inverse_p hp0 κ η)
      have hid := projected_residual_source_identity hΩ hΩb hgraph p κ hp hq ξ z RU RV
        (fun j => ⟨(hspec j).1,(hspec j).2.1,(hspec j).2.2.1,(hspec j).2.2.2.1⟩) x hx
      have hfu : f x = -(∑ j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)^p+
          ∑ j,(max (matchedCellV p κ hp hq ξ z j x) 0)^p := by change projectedResidualU _ _ _ _ _ _ _ _ _ _ _ _ = _; rw [hid.1]; ring
      have hgv : g x = -(∑ j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)^(κ*p)+
          ∑ j,(max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p) := by change projectedResidualV _ _ _ _ _ _ _ _ _ _ _ _ = _; rw [hid.2.1]; ring
      have hb := weighted_pair_split hfu hgv (hw x) (show (0:ℝ) < 1 by norm_num) (hw x)
        (by simpa only [abs_neg,div_one] using he') (by simpa only [Finset.mem_univ,Finset.sum_const_zero] using hs')
      calc
        _ ≤ (1+B)*ε^η/p := by convert! hb using 1; ring
        _ ≤ (A+B+1)*ε^η/p := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : 1+B ≤ A+B+1) (Real.rpow_nonneg hε.le η)) hp0.le
  have hh := paired_starGauge_bound (show 0 ≤ (A+B+1)*ε^η/p by positivity)
    (fun x _ => zero_lt_one.trans_le (hw x)) hbound
  refine ⟨hh.1,hh.2.1,?_⟩
  convert! hh.2.2 using 1
  ring

end PlanarArxiv.Construction
