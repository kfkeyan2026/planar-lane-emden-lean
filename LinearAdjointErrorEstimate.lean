import LinearCutoffAdjointTesting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set MeasureTheory
noncomputable section
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem abs_six_terms (a b c d e f : ℝ) :
    |a+b+c+d-e-f| ≤ |a|+|b|+|c|+|d|+|e|+|f| := by
  have h1 := abs_add_le (a+b+c+d-e) (-f)
  have h2 := abs_add_le (a+b+c+d) (-e)
  have h3 := abs_add_le (a+b+c) d
  have h4 := abs_add_le (a+b) c
  have h5 := abs_add_le a b
  simp only [← sub_eq_add_neg,abs_neg] at h1 h2
  linarith

private theorem abs_four_product {a d M T : ℝ} (ha : |a| ≤ M) (hd : |d| ≤ T)
    (b c : ℝ) : |a*b*c*d| ≤ M*T*(|b| * |c|) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  have had := mul_le_mul ha hd (abs_nonneg d) hM
  calc
    _ = (|a| * |d|)*(|b| * |c|) := by simp only [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right had (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Exact six-term adjoint error bound; the discrepancy keeps its cutoff
factor, so only its true local L1 norm is needed later. -/
theorem adjoint_error_pointwise {u v χ D₁ D₂ Tu Tv Eu Ev h₁ h₂ M T B : ℝ}
    (huv : |u|+|v| ≤ M) (hTT : |Tu|+|Tv| ≤ T) (hχ : |χ| ≤ B) :
    |u*χ*D₁*Tu + v*χ*D₂*Tv + u*Ev+v*Eu-h₁*χ*Tv-h₂*χ*Tu| ≤
      M*T*(|χ| * (|D₁|+|D₂|))+M*(|Eu|+|Ev|)+B*T*(|h₁|+|h₂|) := by
  have hu : |u| ≤ M := (le_add_of_nonneg_right (abs_nonneg v)).trans huv
  have hv : |v| ≤ M := (le_add_of_nonneg_left (abs_nonneg u)).trans huv
  have hTu : |Tu| ≤ T := (le_add_of_nonneg_right (abs_nonneg Tv)).trans hTT
  have hTv : |Tv| ≤ T := (le_add_of_nonneg_left (abs_nonneg Tu)).trans hTT
  have hB : 0 ≤ B := (abs_nonneg _).trans hχ
  have h1 := abs_four_product hu hTu χ D₁
  have h2 := abs_four_product hv hTv χ D₂
  have h3 : |u*Ev| ≤ M*|Ev| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have h4 : |v*Eu| ≤ M*|Eu| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have h5 : |h₁*χ*Tv| ≤ B*T*|h₁| := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hχ hTv (abs_nonneg _) hB) (abs_nonneg h₁)
    simp only [abs_mul] at *
    nlinarith only [h]
  have h6 : |h₂*χ*Tu| ≤ B*T*|h₂| := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hχ hTu (abs_nonneg _) hB) (abs_nonneg h₂)
    simp only [abs_mul] at *
    nlinarith only [h]
  have hh := abs_six_terms (u*χ*D₁*Tu) (v*χ*D₂*Tv) (u*Ev) (v*Eu) (h₁*χ*Tv) (h₂*χ*Tu)
  nlinarith only [hh,h1,h2,h3,h4,h5,h6]

/-- True integration of the pointwise error bound. The four input integrals
are the actual discrepancy, commutator, and source L1 quantities. -/
theorem adjoint_error_integral_bound {Ω : Set E} (hΩ : MeasurableSet Ω)
    {u v χ D₁ D₂ Tu Tv Eu Ev h₁ h₂ : E → ℝ} {M T B : ℝ}
    (_hM : 0 ≤ M) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (huv : ∀ x∈Ω, |u x|+|v x| ≤ M)
    (hTT : ∀ x∈Ω, |Tu x|+|Tv x| ≤ T) (hχ : ∀ x∈Ω, |χ x| ≤ B)
    (hD : IntegrableOn (fun x => |χ x| * (|D₁ x|+|D₂ x|)) Ω)
    (hE : IntegrableOn (fun x => |Eu x|+|Ev x|) Ω)
    (hh : IntegrableOn (fun x => |h₁ x|+|h₂ x|) Ω)
    (hi : IntegrableOn (fun x => u x*χ x*D₁ x*Tu x + v x*χ x*D₂ x*Tv x +
      u x*Ev x+v x*Eu x-h₁ x*χ x*Tv x-h₂ x*χ x*Tu x) Ω) :
    |∫ x in Ω,u x*χ x*D₁ x*Tu x + v x*χ x*D₂ x*Tv x +
      u x*Ev x+v x*Eu x-h₁ x*χ x*Tv x-h₂ x*χ x*Tu x| ≤
        M*T*(∫ x in Ω,|χ x| * (|D₁ x|+|D₂ x|)) +
        M*(∫ x in Ω,|Eu x|+|Ev x|) + B*T*(∫ x in Ω,|h₁ x|+|h₂ x|) := by
  have hmaj := ((hD.const_mul (M*T)).add (hE.const_mul M)).add (hh.const_mul (B*T))
  have hbound : ∀ᵐ x ∂volume.restrict Ω,
      |u x*χ x*D₁ x*Tu x + v x*χ x*D₂ x*Tv x +
        u x*Ev x+v x*Eu x-h₁ x*χ x*Tv x-h₂ x*χ x*Tu x| ≤
      M*T*(|χ x| * (|D₁ x|+|D₂ x|))+M*(|Eu x|+|Ev x|)+B*T*(|h₁ x|+|h₂ x|) := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact adjoint_error_pointwise (huv x hx) (hTT x hx) (hχ x hx)
  have he := integral_mono_ae hi.abs hmaj hbound
  have hn := norm_integral_le_integral_norm (f := fun x =>
    u x*χ x*D₁ x*Tu x + v x*χ x*D₂ x*Tv x +
      u x*Ev x+v x*Eu x-h₁ x*χ x*Tv x-h₂ x*χ x*Tu x) (μ := volume.restrict Ω)
  simp only [Real.norm_eq_abs] at hn
  have hsum : (∫ x in Ω,M*T*(|χ x| * (|D₁ x|+|D₂ x|))+M*(|Eu x|+|Ev x|)+
      B*T*(|h₁ x|+|h₂ x|)) =
      M*T*(∫ x in Ω,|χ x| * (|D₁ x|+|D₂ x|)) +
      M*(∫ x in Ω,|Eu x|+|Ev x|) + B*T*(∫ x in Ω,|h₁ x|+|h₂ x|) := by
    have ha : (∫ x in Ω,M*T*(|χ x| * (|D₁ x|+|D₂ x|))+M*(|Eu x|+|Ev x|)+
        B*T*(|h₁ x|+|h₂ x|)) =
        (∫ x in Ω,M*T*(|χ x| * (|D₁ x|+|D₂ x|))+M*(|Eu x|+|Ev x|)) +
        (∫ x in Ω,B*T*(|h₁ x|+|h₂ x|)) :=
      integral_add ((hD.const_mul (M*T)).add (hE.const_mul M)) (hh.const_mul (B*T))
    have hb : (∫ x in Ω,M*T*(|χ x| * (|D₁ x|+|D₂ x|))+M*(|Eu x|+|Ev x|)) =
        (∫ x in Ω,M*T*(|χ x| * (|D₁ x|+|D₂ x|))) +
        (∫ x in Ω,M*(|Eu x|+|Ev x|)) :=
      integral_add (hD.const_mul (M*T)) (hE.const_mul M)
    rw [ha,hb]
    simp only [integral_const_mul]
  exact (hn.trans he).trans_eq hsum

/-- Substituting the three true integral bounds preserves their separate
smallness factors; no multiplier estimate is a premise. -/
theorem adjoint_error_integral_three_bounds {Ω : Set E} (hΩ : MeasurableSet Ω)
    {u v χ D₁ D₂ Tu Tv Eu Ev h₁ h₂ : E → ℝ} {M T B CD CE CS ρ ε H : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (huv : ∀ x∈Ω, |u x|+|v x| ≤ M)
    (hTT : ∀ x∈Ω, |Tu x|+|Tv x| ≤ T) (hχ : ∀ x∈Ω, |χ x| ≤ B)
    (hD : IntegrableOn (fun x => |χ x| * (|D₁ x|+|D₂ x|)) Ω)
    (hE : IntegrableOn (fun x => |Eu x|+|Ev x|) Ω)
    (hh : IntegrableOn (fun x => |h₁ x|+|h₂ x|) Ω)
    (hi : IntegrableOn (fun x => u x*χ x*D₁ x*Tu x + v x*χ x*D₂ x*Tv x +
      u x*Ev x+v x*Eu x-h₁ x*χ x*Tv x-h₂ x*χ x*Tu x) Ω)
    (hDb : (∫ x in Ω,|χ x| * (|D₁ x|+|D₂ x|)) ≤ CD*ρ)
    (hEb : (∫ x in Ω,|Eu x|+|Ev x|) ≤ CE*ε)
    (hSb : (∫ x in Ω,|h₁ x|+|h₂ x|) ≤ CS*H) :
    |∫ x in Ω,u x*χ x*D₁ x*Tu x + v x*χ x*D₂ x*Tv x +
      u x*Ev x+v x*Eu x-h₁ x*χ x*Tv x-h₂ x*χ x*Tu x| ≤
      M*T*CD*ρ + M*CE*ε + B*T*CS*H := by
  have hmain := adjoint_error_integral_bound hΩ hM hT hB huv hTT hχ hD hE hh hi
  have hdb := mul_le_mul_of_nonneg_left hDb (mul_nonneg hM hT)
  have heb := mul_le_mul_of_nonneg_left hEb hM
  have hsb := mul_le_mul_of_nonneg_left hSb (mul_nonneg hB hT)
  calc
    _ ≤ _ := hmain
    _ ≤ M*T*(CD*ρ)+M*(CE*ε)+B*T*(CS*H) := add_le_add (add_le_add hdb heb) hsb
    _ = _ := by ring

end RadialPower.ProjectedLinear
