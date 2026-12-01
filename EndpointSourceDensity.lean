import ConstructionSelectedEnergyDensity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual source densities, with precisely one fewer physical power than
the energy densities, along the identical selected parameter path. -/
theorem SelectedInnerScale.path_source_density
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    {A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K}
    {Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K} (h : SelectedInnerScale A Ξ)
    {p : ℕ → ℝ} (hp : ∀ n, P ≤ p n) (hpl : Tendsto p atTop atTop)
    (κ : ℕ → Icc k₀ k₁) {κ₀ : ℝ} (hκ : Tendsto (fun n => (κ n : ℝ)) atTop (𝓝 κ₀))
    (hκ₀ : 0 < κ₀) (i : Fin N) (y : E) :
    let a := fun n => A (p n) (hp n)
    let t := fun n => (κ n,Ξ (p n) (hp n) (κ n))
    let L := fun n => p n * concentrationRate (κ n) + (((a n).d (t n)).z i).1
    let δ := fun n => Real.exp (-L n)
    let x := fun n => (Ξ (p n) (hp n) (κ n) : Fin N → E) i + δ n • y
    let b := globalSolution (massRatioParameter globalSolution κ₀)
    Tendsto (fun n => (δ n)^2*p n*(max ((a n).correctedV (t n) (x n)) 0)^(p n)) atTop
      (𝓝 (Real.exp (1/(1+κ₀))/κ₀*Real.exp (b.v ‖y‖))) ∧
    Tendsto (fun n => (δ n)^2*p n*(max ((a n).correctedU (t n) (x n)) 0)^((κ n : ℝ)*p n)) atTop
      (𝓝 (Real.exp (κ₀/(1+κ₀))*Real.exp (b.u ‖y‖))) := by
  intro a t L δ x b
  let AU := fun n => amplitudeU (p n) ((κ n : ℝ)*p n) (L n)
  let AV := fun n => amplitudeV (p n) ((κ n : ℝ)*p n) (L n)
  let un := fun n => ((κ n : ℝ)*p n)*((a n).correctedU (t n) (x n)/AU n-1)
  let vn := fun n => p n*((a n).correctedV (t n) (x n)/AV n-1)
  have ham := h.path_scales hp hpl κ hκ hκ₀ i
  have hval := h.path_normalized_values hp hpl κ hκ hκ₀ i y
  have hvlim: Tendsto (fun n=>(AU n/(κ n:ℝ))*powerSource (p n) (vn n)) atTop
      (𝓝 (Real.exp (1/(1+κ₀))/κ₀*Real.exp (b.v ‖y‖))) :=
    (ham.2.1.div hκ hκ₀.ne').mul (powerSource_tendsto_exp_of_exponent hpl hval.2)
  have hulim: Tendsto (fun n=>AV n*powerSource ((κ n:ℝ)*p n) (un n)) atTop
      (𝓝 (Real.exp (κ₀/(1+κ₀))*Real.exp (b.u ‖y‖))) :=
    ham.2.2.mul (powerSource_tendsto_exp_of_exponent (hκ.pos_mul_atTop hκ₀ hpl) hval.1)
  have hid (n:ℕ) :
      (δ n)^2*p n*(max ((a n).correctedV (t n) (x n)) 0)^(p n)=
        (AU n/(κ n:ℝ))*powerSource (p n) (vn n) ∧
      (δ n)^2*p n*(max ((a n).correctedU (t n) (x n)) 0)^((κ n:ℝ)*p n)=
        AV n*powerSource ((κ n:ℝ)*p n) (un n) := by
    have hp1 : 1 < p n := by simpa only [(a n).hdp] using ((a n).d (t n)).hp
    have hq1 : 1 < (κ n : ℝ)*p n := by
      simpa only [(a n).hdp,(a n).hdk] using ((a n).d (t n)).hq
    have hp0 : p n ≠ 0 := by linarith
    have hq0 : (κ n : ℝ)*p n ≠ 0 := by linarith
    have hk0 : (κ n : ℝ) ≠ 0 := (mul_ne_zero_iff.mp hq0).1
    have hA : AU n ≠ 0 := Real.exp_ne_zero _
    have hB : AV n ≠ 0 := Real.exp_ne_zero _
    have hu : (AU n/((κ n:ℝ)*p n))*((κ n:ℝ)*p n+un n)=(a n).correctedU (t n) (x n) := by
      dsimp only [un]
      field_simp [hA,hq0,hk0]
      ring
    have hv : (AV n/p n)*(p n+vn n)=(a n).correctedV (t n) (x n) := by
      dsimp only [vn]
      field_simp [hB,hp0]
      ring
    have hh:=actual_physical_power_factors hp1 hq1 (L n) (vn n) (un n)
    change (max ((AV n/p n)*(p n+vn n)) 0)^(p n)=
        AU n/(((κ n:ℝ)*p n)*(δ n)^2)*powerSource (p n) (vn n) ∧
      (max ((AU n/((κ n:ℝ)*p n))*((κ n:ℝ)*p n+un n)) 0)^((κ n:ℝ)*p n)=
        AV n/(p n*(δ n)^2)*powerSource ((κ n:ℝ)*p n) (un n) ∧ _ at hh
    rw [hv,hu] at hh
    constructor
    · rw [hh.1]
      dsimp only [δ]
      field_simp
    · rw [hh.2.1]
      dsimp only [δ]
      field_simp
  exact ⟨hvlim.congr' (Eventually.of_forall fun n=>(hid n).1.symm),
    hulim.congr' (Eventually.of_forall fun n=>(hid n).2.symm)⟩

end RadialPower.ReducedEquations
