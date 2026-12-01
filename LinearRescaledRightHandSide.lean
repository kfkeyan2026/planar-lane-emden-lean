import LinearPhysicalScaleBounds
import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.ProjectedLinear
open Residual ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal two forcing terms, including the single shared multiplier
sum, are uniformly bounded after physical rescaling. This uses true finite
star gauges rather than a conditional supremum bound. -/
theorem actual_rescaled_linear_source_bound {n : ℕ} {Ω : Set Plane}
    (hb : Bornology.IsBounded Ω) {p κ E σ B : ℝ}
    (hp : 0 ≤ p) (hκ : 0 < κ) (hσ : 0 ≤ 2+σ) (hσ2 : σ ≤ 2)
    {χ : ℝ → ℝ} (hχ : ∀r, |χ r| ≤ B)
    (ell : Fin n → ℝ) (hell : ∀j, |ell j| ≤ E) (ξ : Fin n → Plane)
    (c : Fin n×Fin 2 → ℝ) {f g : Plane → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    let δ := fun j => Real.exp (-(p*concentrationRate κ+ell j))
    let H := starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g
    ∀i : Fin n, ∀x∈Ω,
      (δ i)^2*(|f x+∑j,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x|+
        |g x+∑j,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x|) ≤
      (Real.exp (2*E)+n*Real.exp (4*E))*(H+512*B*(∑j,|c j|)) := by
  dsimp only
  let δ := fun j => Real.exp (-(p*concentrationRate κ+ell j))
  have hd (j : Fin n) : 0<δ j := Real.exp_pos _
  have hB : 0≤B := (abs_nonneg (χ 0)).trans (hχ 0)
  have hf0 := (continuous_datum_starGauge hb hf (fun x _ => (residualWeight_bounds σ δ ξ hd x).1)).2.1
  have hg0 := (continuous_datum_starGauge hb hg (fun x _ => (residualWeight_bounds σ δ ξ hd x).1)).2.1
  intro i x hx
  have hsrc := actual_linear_sources_weighted_bound hb hf hg hχ hσ2 δ hd ξ c x hx
  have hw := actual_rescaled_weight_bound hp hκ hσ ell hell ξ i x
  have hnon : 0 ≤ starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g+
      512*B*(∑j,|c j|) := by positivity
  calc
    _ ≤ (δ i)^2*((starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g+
        512*B*(∑j,|c j|))*residualWeight σ δ ξ x) :=
      mul_le_mul_of_nonneg_left hsrc (sq_nonneg _)
    _ = ((δ i)^2*residualWeight σ δ ξ x)*(starGauge Ω (residualWeight σ δ ξ) f+
        starGauge Ω (residualWeight σ δ ξ) g+512*B*(∑j,|c j|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw hnon

/-- Quantitative right-hand side bound from the already-derived potential
coefficient bound. No derivative, compactness or right-hand-side bound is
an input; the multiplier sum is the actual manuscript expression. -/
theorem rescaled_linear_rhs_bound {n : ℕ} {Ω : Set Plane}
    (hb : Bornology.IsBounded Ω) {E σ B CP : ℝ} (hCP : 0 ≤ CP)
    (hσ : 0 ≤ 2+σ) (hσ2 : σ ≤ 2) {χ : ℝ → ℝ} (hχ : ∀r, |χ r| ≤ B) :
    ∃ C : ℝ, 0<C ∧ ∀p κ : ℝ, 0≤p → 0<κ →
      ∀ell : Fin n → ℝ, (∀j, |ell j|≤E) → ∀ξ : Fin n → Plane,
      ∀A D u v f g : Plane → ℝ, ∀c : Fin n×Fin 2 → ℝ,
      ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      (∀x∈Ω,0≤A x ∧ 0≤D x) →
      (∀i : Fin n, ∀x∈Ω, (Real.exp (-(p*concentrationRate κ+ell i)))^2*(A x+D x)≤CP) →
      ∀M : ℝ, 0≤M → (∀x∈Ω,|u x|+|v x|≤M) →
      let δ := fun j => Real.exp (-(p*concentrationRate κ+ell j))
      let H := starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g
      ∀i : Fin n, ∀x∈Ω,
        (δ i)^2*(|A x*v x+(f x+∑j,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x)|+
          |D x*u x+(g x+∑j,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x)|) ≤
        C*(M+H+∑j,|c j|) := by
  have hB : 0≤B := (abs_nonneg (χ 0)).trans (hχ 0)
  let W := Real.exp (2*E)+n*Real.exp (4*E)
  have hW : 0<W := by dsimp [W]; positivity
  let C := 1+CP+W*(1+512*B)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro p κ hp hκ ell hell ξ A D u v f g c hf hg hnon hpot M hM huv
  dsimp only
  let δ := fun j => Real.exp (-(p*concentrationRate κ+ell j))
  let H := starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g
  let S := ∑j,|c j|
  have hd (j : Fin n) : 0<δ j := Real.exp_pos _
  have hH : 0≤H := add_nonneg
    (continuous_datum_starGauge hb hf (fun x _ => (residualWeight_bounds σ δ ξ hd x).1)).2.1
    (continuous_datum_starGauge hb hg (fun x _ => (residualWeight_bounds σ δ ξ hd x).1)).2.1
  have hS : 0≤S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  intro i x hx
  let Q := ∑j,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x
  have hsrc : (δ i)^2*(|f x+Q|+|g x+Q|)≤W*(H+512*B*S) :=
    actual_rescaled_linear_source_bound hb hp hκ hσ hσ2 hχ ell hell ξ c hf hg i x hx
  have hpx := hpot i x hx
  obtain ⟨ha,hb'⟩ := hnon x hx
  have hvM : |v x|≤M := (le_add_of_nonneg_left (abs_nonneg _)).trans (huv x hx)
  have huM : |u x|≤M := (le_add_of_nonneg_right (abs_nonneg _)).trans (huv x hx)
  have hap : |A x*v x|+|D x*u x|≤(A x+D x)*M := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb']
    nlinarith [mul_le_mul_of_nonneg_left hvM ha,mul_le_mul_of_nonneg_left huM hb']
  have hab : (δ i)^2*(|A x*v x|+|D x*u x|)≤CP*M := by
    calc
      _ ≤ (δ i)^2*((A x+D x)*M) := mul_le_mul_of_nonneg_left hap (sq_nonneg _)
      _ = ((δ i)^2*(A x+D x))*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpx hM
  have htri : |A x*v x+(f x+Q)|+|D x*u x+(g x+Q)|≤
      (|A x*v x|+|D x*u x|)+(|f x+Q|+|g x+Q|) := by
    linarith [abs_add_le (A x*v x) (f x+Q),abs_add_le (D x*u x) (g x+Q)]
  have hscale := mul_le_mul_of_nonneg_left htri (sq_nonneg (δ i))
  change (δ i)^2*(_+_)≤C*(M+H+S)
  calc
    _ ≤ CP*M+W*(H+512*B*S) := by nlinarith only [hscale,hab,hsrc]
    _ ≤ C*(M+H+S) := by
      have hCM : CP≤C := by dsimp [C]; nlinarith [mul_nonneg hW.le (show 0≤1+512*B by positivity)]
      have hCH : W≤C := by dsimp [C]; nlinarith [mul_nonneg hW.le hB]
      have hCS : W*(512*B)≤C := by dsimp [C]; nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hCM hM,
        mul_le_mul_of_nonneg_right hCH hH,mul_le_mul_of_nonneg_right hCS hS]

end RadialPower.ProjectedLinear
