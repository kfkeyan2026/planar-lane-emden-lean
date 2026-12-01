import PaperNonlinearActualCoreSecond
import NonlinearExteriorSecond
import PaperResidualExteriorUniform
import ResidualWeightFacts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set RadialShooting
open scoped BigOperators
namespace PlanarArxiv.Construction
open Matching ProjectionCell MatchingGreen Geometric ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Full-domain true second derivative bound for the actual matched projected
sums. The core bounds come from finite-profile decay on the entire shifted
segment; the exterior bound comes from actual C/p decay and superexponential
positive powers. The only error inputs are the already proved geometric and
projection remainder conclusions, never the desired derivative bound. -/
theorem uniform_actual_second_derivative_bound {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u σ ρ E Cg Cr C₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hσm : 2+σ ≤ m)
    (hρ : 0 < ρ) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hC₀ : 0 ≤ C₀)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, Metric.ball (ξ i) (4*ρ) ⊆ Ω) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → 2 < p ∧ 2 < κ*p ∧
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
      ∀ x ∈ Ω, ∀ hV hU : ℝ, |hV| ≤ C₀/p → |hU| ≤ C₀/p →
      |deriv (deriv (fun t : ℝ => (max t 0)^p))
          ((∑ j, matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)+hV)|+
        |deriv (deriv (fun t : ℝ => (max t 0)^(κ*p)))
          ((∑ j, matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)+hU)| ≤
        C*p*residualWeight σ (fun j => Real.exp (-(p*concentrationRate κ+(z j).1))) ξ x := by
  obtain ⟨P₁,A,hP₁,hA,hcore⟩ := uniform_actual_core_second_derivative (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm (show 0 ≤ 3*ρ by positivity) hE hCg hCr hC₀
  obtain ⟨P₂,B,_hP₂,hB,hext⟩ := uniform_actual_projected_sums_exterior
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE hK hinside
  obtain ⟨P₃,_hP₃,hsmall⟩ := uniform_small_second_derivatives (k₀:=k₀) (k₁:=k₁)
    hB.le hC₀ hk₀ (show (0:ℝ) ≤ 0 by norm_num)
  refine ⟨max P₁ (max P₂ P₃),A+1,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hpP
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₃ : P₃ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  obtain ⟨hp2,hq2,hl⟩ := hcore p κ hp₁ hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ hξ z hz RU RV hspec hmatch hgeom x hx hV hU hhV hhU
  have hp0 : 0 < p := by linarith
  let w := residualWeight σ (fun j => Real.exp (-(p*concentrationRate κ+(z j).1))) ξ
  have hw := residualWeight_bounds σ (fun j => Real.exp (-(p*concentrationRate κ+(z j).1)))
    ξ (fun _ => Real.exp_pos _) x
  have hw0 : 0 ≤ w x := le_trans (by norm_num) hw.1
  by_cases hlocal : ∃ i, x ∈ Metric.ball (ξ i) (3*ρ)
  · obtain ⟨i,hi⟩ := hlocal
    have hb := hl hp hq ξ z hz RU RV hmatch i x hi
      (hgeom i x hi).1 (hgeom i x hi).2 hV hU hhV hhU
    let δ := Real.exp (-(p*concentrationRate κ+(z i).1))
    let r := δ⁻¹*‖x-ξ i‖
    have hδ : 0 < δ := Real.exp_pos _
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have htail : (1+r)^(-m) ≤ (1+r)^(-(2+σ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hid : (1+r)^(-(2+σ))/δ^2 = scaledBubbleWeight σ δ (ξ i) x := by
      rw [Real.rpow_neg (by linarith : 0 ≤ 1+r)]
      simp only [scaledBubbleWeight,r,div_eq_mul_inv]
      ring
    have hbound :
        |deriv (deriv (fun t : ℝ => (max t 0)^p))
          ((∑ j, matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)+hV)|+
        |deriv (deriv (fun t : ℝ => (max t 0)^(κ*p)))
          ((∑ j, matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)+hU)| ≤
            A*p*scaledBubbleWeight σ δ (ξ i) x := by
      calc
        _ ≤ (A*p*(1+r)^(-m))/δ^2 := (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by simpa only [r,δ,mul_comm] using hb)
        _ ≤ (A*p*(1+r)^(-(2+σ)))/δ^2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left htail (mul_nonneg hA.le hp0.le)) (sq_nonneg δ)
        _ = A*p*scaledBubbleWeight σ δ (ξ i) x := by rw [mul_div_assoc,hid]
    calc
      _ ≤ A*p*scaledBubbleWeight σ δ (ξ i) x := hbound
      _ ≤ A*p*w x := mul_le_mul_of_nonneg_left (hw.2 i) (mul_nonneg hA.le hp0.le)
      _ ≤ (A+1)*p*w x := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+1) hp0.le) hw0
  · have haway : ∀ i, ρ ≤ ‖x-ξ i‖ := by
      intro i
      have hn : ¬ x ∈ Metric.ball (ξ i) (3*ρ) := fun hi => hlocal ⟨i,hi⟩
      have hd : 3*ρ ≤ ‖x-ξ i‖ := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hn
      linarith
    have he := (hext p κ hp₂ hκ).2.2 hp hq ξ hξ z RU RV hz hspec x (subset_closure hx) haway
    have hs := (hsmall p κ hp₃ hκ).2.2 _ _ hU hV he.2.2 hhU hhV
    simp only [neg_zero,zero_mul,Real.exp_zero] at hs
    exact hs.trans (by nlinarith [mul_nonneg (mul_nonneg hA.le hp0.le) hw0,hw.1])

end PlanarArxiv.Construction
