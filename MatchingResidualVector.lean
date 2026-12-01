import MatchingActualResidualRows
import MatchingGeometryBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
open scoped ContDiff BigOperators
namespace RadialPower.Matching
open C1Algebra
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem bound_pair_pi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {f : X → Fin n → ℝ×ℝ} {x : X} {C : ℝ} (hC : 0≤C)
    (hf : ∀ i,BoundAt (fun y=>(f y i).1) x C ∧ BoundAt (fun y=>(f y i).2) x C) :
    DifferentiableAt ℝ f x ∧ ‖f x‖≤C ∧ ‖fderiv ℝ f x‖≤C := by
  let L := ContinuousLinearMap.pi (fun i : Fin n=>
    (fderiv ℝ (fun y=>(f y i).1) x).prod (fderiv ℝ (fun y=>(f y i).2) x))
  have hd : HasFDerivAt f L x := hasFDerivAt_pi.mpr
    (fun i=>(hf i).1.1.hasFDerivAt.prodMk (hf i).2.1.hasFDerivAt)
  refine ⟨hd.differentiableAt,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    exact max_le (hf i).1.2.1 (hf i).2.2.1
  · rw [hd.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))).mpr
    intro i
    exact max_le
      (((fderiv ℝ (fun y=>(f y i).1) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hf i).1.2.2 (norm_nonneg v)))
      (((fderiv ℝ (fun y=>(f y i).2) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hf i).2.2.2 (norm_nonneg v)))

/-- The literal full matching residual has uniformly small actual joint
Frechet derivative on a compact configuration set and a bounded state set.
The hypotheses concern only original radial data and actual geometry. -/
theorem ExpansionParameterInterval.uniform_matching_residual_C1
    {n : ℕ} {k₀ k₁ m l u S : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hS : 1≤S)
    {R : Plane → ℝ} {G : Plane → Plane → ℝ} {K : Set (Fin n → Plane)}
    (hK : IsCompact K)
    (hR : ∀ ξ∈K,∀ i,ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀ ξ∈K,∀ i j,i≠j → ContDiffAt ℝ 1 (fun y : Plane×Plane=>G y.1 y.2) (ξ i,ξ j)) :
    ∃ P A : ℝ,0<P ∧ 0<A ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀ ξ∈K,∀ z : Fin n → ℝ×ℝ,‖z‖≤S →
      ContDiffAt ℝ 1 (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>matchingResidual p κ R G w.1 w.2) (ξ,z) ∧
      ‖matchingResidual p κ R G ξ z‖≤A/p ∧
      ‖fderiv ℝ (fun w : (Fin n → Plane)×(Fin n → ℝ×ℝ)=>matchingResidual p κ R G w.1 w.2) (ξ,z)‖≤A/p := by
  obtain ⟨M,hM,hgeo⟩ := geometry_joint_uniform_C1 hK hR hG
  obtain ⟨P₁,A,hP₁,hA,hrows⟩ := ExpansionParameterInterval.uniform_actual_matching_rows
    hJ hk₀ hk hS hM.le n
  obtain ⟨P₂,D,hP₂,_hD,hcoeff⟩ := ExpansionParameterInterval.uniform_shifted_coefficient_smallness
    hJ hk₀ hk (zero_le_one.trans hS)
  refine ⟨max P₁ P₂,A,hP₁.trans_le (le_max_left _ _),hA,?_⟩
  intro p κ hp hκ ξ hξ z hz
  have hp₁ : P₁≤p := (le_max_left _ _).trans hp
  have hp₂ : P₂≤p := (le_max_right _ _).trans hp
  have hp0 : 0<p := hP₁.trans_le hp₁
  have hg := hgeo ξ hξ z
  have hh := hrows p κ hp₁ hκ R G ξ z hz (fun i=>(hg.1 i).2) (fun i j hij=>(hg.2 i j hij).2)
  have hv := bound_pair_pi (div_pos hA hp0).le hh
  refine ⟨matchingResidual_contDiffAt p κ ?_ (hR ξ hξ) (hG ξ hξ),hv.2⟩
  intro i
  have ht : |(z i).2|≤S := (norm_snd_le (z i)).trans ((norm_le_pi_norm z i).trans hz)
  exact (hcoeff p κ (z i).2 hp₂ hκ ht).2.2.1

end RadialPower.Matching
