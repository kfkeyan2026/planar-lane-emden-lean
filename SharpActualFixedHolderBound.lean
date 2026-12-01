import SharpActualHolderForcing
import SharpHolderClosedData
import SharpClosedFirstJetContinuity
import SharpClosedDomainFullHolderBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology NNReal BoundedContinuousFunction
namespace RadialPower.SharpSchauder
open LinearInverse NonlinearFixedPoint Residual ProjectedLinear Geometric Matching MatchingGreen
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

abbrev AugmentedHolderData (Ω : Set E) (α : ℝ≥0) (ι : Type*) :=
  (BoundedHolderSpace (X := closure Ω) (F := ℝ) α ×
    BoundedHolderSpace (X := closure Ω) (F := ℝ) α) × (ι → ℝ)

def augmentedHolderInclusion {Ω : Set E} {α : ℝ≥0} (hα : 0 < α)
    {ι : Type*} [Fintype ι] :
    AugmentedHolderData Ω α ι →L[ℝ]
      ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ) :=
  ((holderToBoundedContinuous hα).prodMap (holderToBoundedContinuous hα)).prodMap
    (ContinuousLinearMap.id ℝ (ι → ℝ))

theorem closed_holder_datum_holder {Ω : Set E} {α : ℝ≥0} (hα : 0 < α)
    (f : BoundedHolderSpace (X := closure Ω) (F := ℝ) α) :
    HolderOnWith ‖f‖₊ α (closedDatumExtension (holderToBoundedContinuous hα f)) (closure Ω) := by
  intro x hx y hy
  simpa only [closedDatumExtension_apply _ x hx, closedDatumExtension_apply _ y hy,
    holderToBoundedContinuous_apply, Subtype.edist_eq] using
    (boundedHolderSpace_holderWith f) ⟨x, hx⟩ ⟨y, hy⟩

/-- The continuous inverse at the actual nonlinear correction has a
bounded C2,alpha upgrade for fixed background. The norm is the usual
Holder data norm, and the outputs are genuine jets of the same solution. -/
theorem actual_fixed_holder_bound_of_continuous_inverse
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} {η C₀ : ℝ} (a : ActualNonlinearCorrection d χ η C₀)
    (z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (hzφ : EqOn (closedDatumExtension z.1) a.φ (closure Ω))
    (hzψ : EqOn (closedDatumExtension z.2) a.ψ (closure Ω))
    (hp : 2 < d.p) (hq : 2 < d.κ*d.p)
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (S : (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ)) →L[ℝ]
      (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ)))
    (hS : ∀ h, d.SharpSolution z χ (closedDatumExtension h.1.1) (closedDatumExtension h.1.2)
      (closedDatumExtension (S h).1.1) (closedDatumExtension (S h).1.2) (S h).2 h.2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h : AugmentedHolderData Ω α (Fin N × Fin 2),
      let t := S (augmentedHolderInclusion hα h)
      ActualC2HolderBound (α : ℝ) (closure Ω) (closedDatumExtension t.1.1) (A*‖h‖) ∧
      ActualC2HolderBound (α : ℝ) (closure Ω) (closedDatumExtension t.1.2) (B*‖h‖) := by
  let X := AugmentedHolderData Ω α (Fin N × Fin 2)
  let D : X →L[ℝ] (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ)) :=
    augmentedHolderInclusion hα
  let T := S.comp D
  let U : X → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ) := fun h => (T h).1
  let F : X → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ) := fun h => (D h).1
  let u : X → E → ℝ := fun h => closedDatumExtension (T h).1.1
  let v : X → E → ℝ := fun h => closedDatumExtension (T h).1.2
  have hs (h : X) : d.SharpSolution z χ (closedDatumExtension (F h).1)
      (closedDatumExtension (F h).2) (u h) (v h) (T h).2 (D h).2 := hS (D h)
  have hreg (h : X) : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ActualC2HolderBound (α : ℝ) (closure Ω) (u h) A ∧
      ActualC2HolderBound (α : ℝ) (closure Ω) (v h) B :=
    actual_correction_sharp_solution_holder d a z hzφ hzψ hp hq hχ hnear (hs h) hα hα1
      (closed_holder_datum_holder hα h.1.1) (closed_holder_datum_holder hα h.1.2)
  have hBu (h : X) : ∃ A : ℝ, 0 ≤ A ∧ ActualC2HolderBound (α : ℝ) (closure Ω) (u h) A := by
    obtain ⟨A, _, hA, _, hAu, _⟩ := hreg h
    exact ⟨A, hA.le, hAu⟩
  have hBv (h : X) : ∃ B : ℝ, 0 ≤ B ∧ ActualC2HolderBound (α : ℝ) (closure Ω) (v h) B := by
    obtain ⟨_, B, _, hB, _, hBv⟩ := hreg h
    exact ⟨B, hB.le, hBv⟩
  have hQ : ∀ j, ContinuousOn (d.testingWeight χ j) (closure Ω) := fun j =>
    (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn
  have hj (x : E) (hx : x ∈ closure Ω) := closed_coupled_first_jets_continuous hΩ hb hgraph
    (d.sharpPotentialU z) (d.sharpPotentialV z) (d.testingWeight χ)
    (d.sharpPotentialU_continuous z) (d.sharpPotentialV_continuous z) hQ F U
    (fun h => (T h).2) (fun h => (D h).2) D.continuous.fst T.continuous.fst T.continuous.snd hs hx
  have haddu (f g : X) : EqOn (u (f+g)) (u f+u g) (closure Ω) := by
    intro x hx
    simp only [u, closedDatumExtension_apply _ x hx, T.map_add, Prod.fst_add,
      Pi.add_apply, BoundedContinuousFunction.add_apply]
  have haddv (f g : X) : EqOn (v (f+g)) (v f+v g) (closure Ω) := by
    intro x hx
    simp only [v, closedDatumExtension_apply _ x hx, T.map_add, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, BoundedContinuousFunction.add_apply]
  have hsmulu (t : ℝ) (f : X) : EqOn (u (t • f)) (t • u f) (closure Ω) := by
    intro x hx
    simp only [u, closedDatumExtension_apply _ x hx, T.map_smul, Pi.smul_apply]
    rfl
  have hsmulv (t : ℝ) (f : X) : EqOn (v (t • f)) (t • v f) (closure Ω) := by
    intro x hx
    simp only [v, closedDatumExtension_apply _ x hx, T.map_smul, Pi.smul_apply]
    rfl
  have hvu (x : E) (hx : x ∈ closure Ω) : Continuous (fun f : X => u f x) := by
    have he : (fun f : X => u f x) = (fun f : X => (T f).1.1 ⟨x,hx⟩) := by
      funext f
      exact closedDatumExtension_apply _ x hx
    rw [he]
    exact (continuous_apply ⟨x,hx⟩).comp (BoundedContinuousFunction.continuous_coe.comp T.continuous.fst.fst)
  have hvv (x : E) (hx : x ∈ closure Ω) : Continuous (fun f : X => v f x) := by
    have he : (fun f : X => v f x) = (fun f : X => (T f).1.2 ⟨x,hx⟩) := by
      funext f
      exact closedDatumExtension_apply _ x hx
    rw [he]
    exact (continuous_apply ⟨x,hx⟩).comp (BoundedContinuousFunction.continuous_coe.comp T.continuous.fst.snd)
  obtain ⟨_, _, A, hA, hAu⟩ := exists_closedDomainJetsCLM_and_bound hΩ
    (finite_C4_uniqueDiffOn_closure hΩ hb hgraph) hα u haddu hsmulu hBu hvu
    (fun x hx => (hj x hx).1)
  obtain ⟨_, _, B, hB, hBv⟩ := exists_closedDomainJetsCLM_and_bound hΩ
    (finite_C4_uniqueDiffOn_closure hΩ hb hgraph) hα v haddv hsmulv hBv hvv
    (fun x hx => (hj x hx).2)
  exact ⟨A, B, hA, hB, fun h => ⟨hAu h, hBv h⟩⟩

end RadialPower.SharpSchauder
