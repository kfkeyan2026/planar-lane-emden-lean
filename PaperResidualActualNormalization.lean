import PaperActualLinearBackground
import ResidualNormalization
import ResidualAmplitudeLower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def actualNormalizedU {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p) (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ)
    (RU : Fin n→Plane→ℝ) (i : Fin n) (x : Plane) : ℝ :=
  normalizedPerturbation (κ*p) (amplitudeU p (κ*p) (p*concentrationRate κ+(z i).1))
    (actualErrorU hΩ hΩb hgraph p κ ξ z i x)
    (localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x)

def actualNormalizedV {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p) (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ)
    (RV : Fin n→Plane→ℝ) (i : Fin n) (x : Plane) : ℝ :=
  normalizedPerturbation p (amplitudeV p (κ*p) (p*concentrationRate κ+(z i).1))
    (actualErrorV hΩ hΩb hgraph p κ ξ z i x)
    (localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x)

theorem actual_normalized_formulas {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p) (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ)
    (RU RV : Fin n→Plane→ℝ)
    (hm : matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
      (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ z=0) (i : Fin n) (x : Plane) :
    let L:=p*concentrationRate κ+(z i).1
    let r:=(Real.exp (-L))⁻¹*‖x-ξ i‖
    (∑j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)=
      (amplitudeU p (κ*p) L/(κ*p))*
        (κ*p+(matchedProfile p κ (z i).2 hp hq).u r+actualNormalizedU hΩ hΩb hgraph p κ hp hq ξ z RU i x) ∧
    (∑j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)=
      (amplitudeV p (κ*p) L/p)*
        (p+(matchedProfile p κ (z i).2 hp hq).v r+actualNormalizedV hΩ hΩb hgraph p κ hp hq ξ z RV i x) := by
  obtain ⟨hu,hv⟩ := actual_matched_sum_identity hΩ hΩb hgraph p κ hp hq ξ z RU RV hm i x
  exact ⟨normalized_local_formula (by linarith) (Real.exp_ne_zero _) hu,
    normalized_local_formula (by linarith) (Real.exp_ne_zero _) hv⟩

/-- The actual physical remainder normalization has a uniform constant
because both genuine amplitudes have a previously proved positive lower
bound. The only error inputs are the unnormalized conclusions of 2.16. -/
theorem uniform_actual_normalized_bounds {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ E Cg Cr : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hE : 0≤E) (hCg : 0≤Cg) (hCr : 0≤Cr) :
    ∃K : ℝ, 0<K ∧ ∀p κ : ℝ, 2≤p → 2≤κ*p → κ∈Icc k₀ k₁ →
      ∀hp : 1<p, ∀hq : 1<κ*p, ∀ξ : Fin n→Plane, ∀z : Fin n→ℝ×ℝ,
      ∀RU RV : Fin n→Plane→ℝ, ∀i : Fin n, |(z i).1|≤E → ∀x : Plane, ∀s : ℝ,
      |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+|actualErrorV hΩ hΩb hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖ →
      |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
        |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x|≤
          Cr*(Real.exp (-(p*concentrationRate κ)))^s/p →
      |actualNormalizedU hΩ hΩb hgraph p κ hp hq ξ z RU i x|≤
        K*(‖x-ξ i‖+(Real.exp (-(p*concentrationRate κ)))^s) ∧
      |actualNormalizedV hΩ hΩb hgraph p κ hp hq ξ z RV i x|≤
        K*(‖x-ξ i‖+(Real.exp (-(p*concentrationRate κ)))^s) := by
  let b₀ : ℝ := Real.exp (-(2*E+2/k₀+2*k₁+1))
  have hb₀ : 0<b₀ := Real.exp_pos _
  have hk₁ : 0<k₁ := hk₀.trans_le hk
  let C : ℝ := (k₁+1)*Cr
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨Cg+C/b₀+1,by positivity,?_⟩
  intro p κ hp2 hq2 hκ hp hq ξ z RU RV i hell x s he hr
  have hp0 : 0<p := by linarith
  have hq0 : 0<κ*p := by linarith
  have hk0 : 0<κ := hk₀.trans_le hκ.1
  have hlam : 0≤concentrationRate κ := by dsimp [concentrationRate]; positivity
  have hab := (uniform_compact_amplitude_lower k₀ k₁ E hk₀ hk hE).2
    p κ (concentrationRate κ) (z i).1 hp2 hq2 hκ hlam hell
  let e : ℝ := (Real.exp (-(p*concentrationRate κ)))^s
  have he0 : 0≤e := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hCu : κ*Cr≤C := by dsimp [C]; nlinarith [mul_nonneg (sub_nonneg.mpr hκ.2) hCr]
  have hCv : Cr≤C := by dsimp [C]; nlinarith [mul_nonneg hk₁.le hCr]
  have hru : |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|≤C*e/(κ*p) := by
    calc
      _ ≤ Cr*e/p := by dsimp [e]; linarith [abs_nonneg (localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x)]
      _ = (κ*Cr)*e/(κ*p) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCu he0) hq0.le
  have hrv : |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x|≤C*e/p := by
    exact (show _≤Cr*e/p by dsimp [e]; linarith [abs_nonneg (localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x)]).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCv he0) hp0.le)
  exact ⟨normalized_perturbation_bound hq0 hb₀ hab.1 hCg hC (norm_nonneg _) he0
      (by linarith [abs_nonneg (actualErrorV hΩ hΩb hgraph p κ ξ z i x)]) hru,
    normalized_perturbation_bound hp0 hb₀ hab.2 hCg hC (norm_nonneg _) he0
      (by linarith [abs_nonneg (actualErrorU hΩ hΩb hgraph p κ ξ z i x)]) hrv⟩

end PlanarArxiv.Construction
