import MatchingResidualVector
import MatchingImplicitUniform
import MatchingConfigurationDomain
import MatchingInterval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual finite-p matching equations have a constructed unique C1
branch in the unit tube about the literal leading configuration. The actual
residual estimate is proved by the imported concrete coefficient machinery. -/
theorem actual_matching_branch_on_open {n : ℕ} {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    {R : Plane → ℝ} {G : Plane → Plane → ℝ} {U : Set (Fin n → Plane)}
    (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hR : ∀ ξ∈closure U, ∀ i, ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀ ξ∈closure U, ∀ i j, i≠j →
      ContDiffAt ℝ 1 (fun y : Plane×Plane => G y.1 y.2) (ξ i,ξ j)) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      1<p ∧ 1<κ*p ∧ ∃ z : (Fin n → Plane) → (Fin n → ℝ×ℝ),
        ContDiffOn ℝ 1 z U ∧ ∀ ξ∈U,
          ContDiffAt ℝ 1 z ξ ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖≤C/p ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖fderiv ℝ (fun η => z η-leadingConfiguration κ R G η) ξ‖≤C/p ∧
          ∀ y : Fin n → ℝ×ℝ,‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ := by
  obtain ⟨K,hK,hlead⟩ := leadingConfiguration_uniform_C1 (k₁ := k₁) hk₀ hUc hR hG
  obtain ⟨L,hL,hblock⟩ := actual_radial_block_inverse_norm_uniform hk₀ hk
  obtain ⟨P₁,A,hP₁,hA,hres⟩ := ExpansionParameterInterval.uniform_matching_residual_C1
    hJ hk₀ hk (show 1≤K+1 by linarith) hUc hR hG
  obtain ⟨P₂,C,hP₂,hC,hIFT⟩ := PlanarMatching.Implicit.uniform_C1_perturbed_linear_branch
    (X := Fin n → Plane) (Z := Fin n → ℝ×ℝ) (r := 1) (by norm_num) hK.le hL.le hA.le
  let P := max (max P₁ P₂) (max 2 (2/k₀))
  have hP : 0<P := hP₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hp hκ
  have hp₁ : P₁≤p := (le_max_left _ _).trans ((le_max_left _ _).trans hp)
  have hp₂ : P₂≤p := (le_max_right _ _).trans ((le_max_left _ _).trans hp)
  have hp2 : 2≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpk : 2/k₀≤p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0<p := hP.trans_le hp
  have hk0p : 2≤k₀*p := by simpa [mul_comm] using (div_le_iff₀ hk₀).mp hpk
  have hkp : 2≤κ*p := hk0p.trans (mul_le_mul_of_nonneg_right hκ.1 hp0.le)
  have hκ0 : 0<κ := hk₀.trans_le hκ.1
  let z₀ : (Fin n → Plane) → (Fin n → ℝ×ℝ) := leadingConfiguration κ R G
  let E : (Fin n → Plane)×(Fin n → ℝ×ℝ) → (Fin n → ℝ×ℝ) :=
    fun w => matchingResidual p κ R G w.1 w.2
  have hz₀ : ∀ ξ∈U,ContDiffAt ℝ 1 z₀ ξ := by
    intro ξ hξ
    exact leadingConfiguration_contDiffAt κ (hR ξ (subset_closure hξ)) (hG ξ (subset_closure hξ))
  have hDz₀ : ∀ ξ∈U,‖fderiv ℝ z₀ ξ‖≤K := by
    intro ξ hξ
    exact (hlead κ hκ ξ (subset_closure hξ)).2
  have hstate (ξ : Fin n → Plane) (hξ : ξ∈U) (y : Fin n → ℝ×ℝ)
      (hy : ‖y-z₀ ξ‖≤1) : ‖y‖≤K+1 := by
    have hb := (hlead κ hκ ξ (subset_closure hξ)).1
    exact (norm_le_norm_sub_add y (z₀ ξ)).trans (by linarith)
  have hE (ξ : Fin n → Plane) (hξ : ξ∈U) (y : Fin n → ℝ×ℝ)
      (hy : ‖y-z₀ ξ‖≤1) :
      ContDiffAt ℝ 1 E (ξ,y) ∧ ‖E (ξ,y)‖≤A/p ∧ ‖fderiv ℝ E (ξ,y)‖≤A/p :=
    hres p κ hp₁ hκ ξ (subset_closure hξ) y (hstate ξ hξ y hy)
  obtain ⟨z,hzOn,hz⟩ := hIFT p hp₂ (radialBlockFamily n hκ0) ((hblock κ hκ).2 n)
    U hU z₀ E hz₀ hDz₀ (fun ξ hξ y hy => (hE ξ hξ y hy).1)
    (fun ξ hξ y hy => (hE ξ hξ y hy).2.1) (fun ξ hξ y hy => (hE ξ hξ y hy).2.2)
  refine ⟨by linarith,by linarith,z,hzOn,?_⟩
  intro ξ hξ
  obtain ⟨hc,hv,hr,he,hd,hu⟩ := hz ξ hξ
  refine ⟨hc,hv,hr,(matchingSystem_zero_iff_perturbed p hκ0 R G ξ (z ξ)).mpr he,hd,?_⟩
  intro y hy heq
  exact hu y hy ((matchingSystem_zero_iff_perturbed p hκ0 R G ξ y).mp heq)

end RadialPower.Matching
