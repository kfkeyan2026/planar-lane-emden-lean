import ReducedC1UniformLogRate
import ReducedC1ConfigurationNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.ReducedC1
open ReducedEquations

/-- Absorption of the exact stress and energy differential constants. -/
theorem normalized_stress_energy_uniform_log {k₀ k₁ m η R M D : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hη : 0 < η)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      (24*Real.pi*R*M*(D*circleApproximationRate p κ m η)+2*Real.pi*R/p)/
        (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ) ≤
        C*Real.log p/p := by
  obtain ⟨P,C,hP,hC,hh⟩ := normalized_circle_rate_uniform_log hk₀ hk hm hη
    (A := 24*Real.pi*R*M*D) (D := 2*Real.pi*R) (by positivity) (by positivity)
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hp hκ
  convert (hh p κ hp hκ).2 using 1; ring

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

/-- The actual canonical normalization and the three genuine asymptotic rates
give a whole-configuration C1 estimate. Only the transparent, unnormalized
per-center field estimates remain to be supplied by the PDE calculation. -/
theorem normalized_configuration_uniform_C1_log {k₀ k₁ m η A₀ A₁ D₀ D₁ : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hη : 0 < η)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      ∀ (K : Set X) (F G : X → ι → Y),
      (∀ x∈K, ∀ j, ContDiffAt ℝ 1 (fun y => F y j) x) →
      (∀ x∈K, ∀ j, ContDiffAt ℝ 1 (fun y => G y j) x) →
      (∀ x∈K, ∀ j, ‖p^2 • F x j-
        (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ) • G x j‖ ≤
        A₀*circleApproximationRate p κ m η+D₀/p) →
      (∀ x∈K, ∀ j, ‖p^2 • fderiv ℝ (fun y => F y j) x-
        (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ) •
          fderiv ℝ (fun y => G y j) x‖ ≤
        A₁*circleApproximationRate p κ m η+D₁/p) →
      let Fn := fun x j => (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
        (p^2 • F x j)
      (∀ x∈K, ContDiffAt ℝ 1 Fn x) ∧ ContDiffOn ℝ 1 Fn K ∧
        configurationC1Error K Fn G ≤ C*Real.log p/p := by
  obtain ⟨P,C,hP,hC,hr⟩ := normalized_circle_rate_uniform_log hk₀ hk hm hη
    (add_nonneg hA₀ hA₁) (add_nonneg hD₀ hD₁)
  obtain ⟨P₀,C₀,hP₀,_hC₀,hr₀⟩ := circleApproximationRate_uniform_log hk₀ hk hm hη
  refine ⟨max P P₀,C,hP.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hp hκ K F G hF hG hv hd
  dsimp only
  have hpP := (le_max_left P P₀).trans hp
  have hp0 := hP.trans_le hpP
  have hpP₀ := (le_max_right P P₀).trans hp
  have hrate0 := (hr₀ p κ hpP₀ hκ).2.1
  obtain ⟨hc,hbound⟩ := hr p κ hpP hκ
  have hC1 x (hx : x∈K) : ContDiffAt ℝ 1
      (fun y j => (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
        (p^2 • F y j)) x := by
    apply contDiffAt_pi.mpr
    intro j
    exact ((hF x hx j).const_smul (p^2)).const_smul _
  refine ⟨hC1,fun x hx => (hC1 x hx).contDiffWithinAt,?_⟩
  have hh := normalized_configurationC1Error_bound hc
    (show 0 ≤ A₀*circleApproximationRate p κ m η+D₀/p by positivity)
    (show 0 ≤ A₁*circleApproximationRate p κ m η+D₁/p by positivity)
    (fun x hx j => (hF x hx j).differentiableAt (by norm_num))
    (fun x hx j => (hG x hx j).differentiableAt (by norm_num)) hv hd
  apply hh.trans
  convert hbound using 1
  congr 1
  ring

/-- When the previously proved C0 estimate is already normalized, only the
new unnormalized differential estimate is needed. This keeps the same F and
the same compact K in the complete sum of supremum norms. -/
theorem normalized_configuration_uniform_C1_log_of_C0 {k₀ k₁ m η C₀ A D : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hη : 0 < η)
    (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      ∀ (K : Set X) (F G : X → ι → Y),
      (∀ x∈K, ∀ j, ContDiffAt ℝ 1 (fun y => F y j) x) →
      (∀ x∈K, ∀ j, ContDiffAt ℝ 1 (fun y => G y j) x) →
      (∀ x∈K, ∀ j, ‖(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
        (p^2 • F x j)-G x j‖ ≤ C₀*Real.log p/p) →
      (∀ x∈K, ∀ j, ‖p^2 • fderiv ℝ (fun y => F y j) x-
        (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ) •
          fderiv ℝ (fun y => G y j) x‖ ≤
        A*circleApproximationRate p κ m η+D/p) →
      let Fn := fun x j => (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
        (p^2 • F x j)
      (∀ x∈K, ContDiffAt ℝ 1 Fn x) ∧ ContDiffOn ℝ 1 Fn K ∧
        configurationC1Error K Fn G ≤ C*Real.log p/p := by
  obtain ⟨P,C,hP,hC,hr⟩ := normalized_circle_rate_uniform_log hk₀ hk hm hη hA hD
  refine ⟨max P (Real.exp 1),C₀+C,hP.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hp hκ K F G hF hG hv hd
  dsimp only
  have hpP := (le_max_left P (Real.exp 1)).trans hp
  have hp0 := hP.trans_le hpP
  have hlog : 0 ≤ Real.log p := by
    have hl : 1 ≤ Real.log p := by
      simpa using Real.log_le_log (Real.exp_pos 1)
        ((le_max_right P (Real.exp 1)).trans hp)
    linarith
  obtain ⟨hc,hbound⟩ := hr p κ hpP hκ
  let a := canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ
  have hC1 x (hx : x∈K) : ContDiffAt ℝ 1 (fun y j => a⁻¹ • (p^2 • F y j)) x := by
    apply contDiffAt_pi.mpr
    intro j
    exact ((hF x hx j).const_smul (p^2)).const_smul _
  refine ⟨hC1,fun x hx => (hC1 x hx).contDiffWithinAt,?_⟩
  have hdn x (hx : x∈K) j :
      ‖fderiv ℝ (fun y => a⁻¹ • (p^2 • F y j)) x-
        fderiv ℝ (fun y => G y j) x‖ ≤ C*Real.log p/p := by
    have hdf := (((hF x hx j).differentiableAt (by norm_num)).hasFDerivAt.const_smul
      (p^2)).const_smul a⁻¹
    change HasFDerivAt (fun y => a⁻¹ • (p^2 • F y j)) _ x at hdf
    rw [hdf.fderiv]
    exact (normalized_vector_error hc (hd x hx j)).trans hbound
  have hh := configurationC1Error_bound_of_components (F := fun y j => a⁻¹ • (p^2 • F y j))
    (show 0 ≤ C₀*Real.log p/p by positivity) (show 0 ≤ C*Real.log p/p by positivity)
    (fun x hx j => (((hF x hx j).const_smul (p^2)).const_smul a⁻¹).differentiableAt
      (by norm_num))
    (fun x hx j => (hG x hx j).differentiableAt (by norm_num)) hv hdn
  apply hh.trans_eq
  ring

end RadialPower.ReducedC1
