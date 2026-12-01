import LinearLowerExponentSize
import LinearCoupledH2OperatorContinuity
import LinearSecondWeakExponentGeneral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} {ι T : Type*} [Fintype ι] [TopologicalSpace T]
local notation "X" => closure Ω →ᵇ ℝ
local notation "Y" => (X×X)×(ι→ℝ)

theorem memWkp_lower_of_memW2 (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {u : E → ℝ} (hu : MemW2 u Ω)
    {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2) : MemWkp 2 (ENNReal.ofReal r) u Ω := by
  obtain ⟨w,hw⟩ := hu
  exact second_weak_derivatives_mono_exponent hΩ w hw
    (by exact_mod_cast ENNReal.ofReal_le_ofReal hr)
    (by exact_mod_cast ENNReal.ofReal_le_ofReal hr2)

/-- Genuine W2,r continuity for the same coupled inverse, uniformly over
the whole unit forcing ball. All weak Hessian representatives are allowed;
their lower-exponent size is controlled by the proved H2 continuity. -/
theorem coupled_inverse_lower_W2_operator_continuousAt
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (A B : T→X) (Q : T→ι→X) (S : T→(X×X)→L[ℝ]Y)
    (a b : T→E→ℝ) (q : T→ι→E→ℝ)
    (hA : ∀ t (x : closure Ω),A t x=a t x) (hB : ∀ t (x : closure Ω),B t x=b t x)
    (hQ : ∀ t j (x : closure Ω),Q t j x=q t j x)
    (hSol : ∀ t (h : X×X),ContinuousCoupledSolution Ω (a t) (b t) (q t)
      (closedDatumExtension h.1) (closedDatumExtension h.2)
      (closedDatumExtension (S t h).1.1) (closedDatumExtension (S t h).1.2) (S t h).2)
    {t₀ : T} (hAc : ContinuousAt A t₀) (hBc : ContinuousAt B t₀)
    (hQc : ∀ j,ContinuousAt (fun t=>Q t j) t₀) (hSc : ContinuousAt S t₀)
    {r : ℝ} (hr : 1 < r) (hr2 : r ≤ 2) :
    (∀ t (h : X×X),MemWkp 2 (ENNReal.ofReal r) (closedDatumExtension (S t h).1.1) Ω ∧
      MemWkp 2 (ENNReal.ofReal r) (closedDatumExtension (S t h).1.2) Ω) ∧
    (∀ t (h : X×X),MemWkp 2 (ENNReal.ofReal r)
      (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω ∧
      MemWkp 2 (ENNReal.ofReal r)
      (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω) ∧
    ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ h : X×X,‖h‖≤1 →
      ∀ wU : DeGiorgi.MemW1pWitness (ENNReal.ofReal r)
        (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω,
      ∀ wdU : ∀ j : Fin 2,DeGiorgi.MemW1pWitness (ENNReal.ofReal r) (fun x=>wU.weakGrad x j) Ω,
      ∀ wV : DeGiorgi.MemW1pWitness (ENNReal.ofReal r)
        (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω,
      ∀ wdV : ∀ j : Fin 2,DeGiorgi.MemW1pWitness (ENNReal.ofReal r) (fun x=>wV.weakGrad x j) Ω,
        secondWeakLpSize wU wdU+secondWeakLpSize wV wdV<ε := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨hind,hdiff,hcont⟩ := coupled_inverse_H2_operator_continuousAt hΩ hb hgraph
    A B Q S a b q hA hB hQ hSol hAc hBc hQc hSc
  refine ⟨fun t h => ⟨memWkp_lower_of_memW2 hΩ (hind t h).1 hr.le hr2,
    memWkp_lower_of_memW2 hΩ (hind t h).2 hr.le hr2⟩,
    fun t h => ⟨memWkp_lower_of_memW2 hΩ (hdiff t h).1 hr.le hr2,
      memWkp_lower_of_memW2 hΩ (hdiff t h).2 hr.le hr2⟩,?_⟩
  intro ε hε
  let C := lowerExponentConstant (volume.restrict Ω) r
  have hC : 0 < C := lowerExponentConstant_pos _ _
  filter_upwards [hcont (ε/C) (div_pos hε hC)] with t ht
  intro h hh wU wdU wV wdV
  obtain ⟨zU,hzU⟩ := (hdiff t h).1
  obtain ⟨zV,hzV⟩ := (hdiff t h).2
  let zdU := fun i => (hzU i).someWitness
  let zdV := fun i => (hzV i).someWitness
  have hU := secondWeakLpSize_le_w22Size hΩ hr.le hr2 wU wdU zU zdU ae_eq_rfl
  have hV := secondWeakLpSize_le_w22Size hΩ hr.le hr2 wV wdV zV zdV ae_eq_rfl
  have ht' := ht h hh zU zdU zV zdV
  calc
    _ ≤ C*(w22Size zU zdU+w22Size zV zdV) := by dsimp [C]; linarith
    _ < C*(ε/C) := mul_lt_mul_of_pos_left ht' hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

end RadialPower.ProjectedLinear
