import SharpPrescribedSolutionAlgebra
import SharpClosedDataTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option warningAsError true

noncomputable section

open Set MeasureTheory
open scoped BoundedContinuousFunction BigOperators

namespace RadialPower.ProjectedLinear

open ProjectionWeak SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem ContinuousPrescribedCoupledSolution.smul
    {ι : Type*} [Fintype ι]
    {Ω : Set E} {a b : E → ℝ} {q : ι → E → ℝ}
    {f g u v : E → ℝ} {c r : ι → ℝ}
    (hΩ : IsOpen Ω)
    (h : ContinuousPrescribedCoupledSolution Ω a b q f g u v c r)
    (c0 : ℝ) :
    ContinuousPrescribedCoupledSolution Ω a b q
      (c0 • f) (c0 • g) (c0 • u) (c0 • v) (c0 • c) (c0 • r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ContinuousOn (fun x => c0 * u x) (closure Ω)
    exact continuousOn_const.mul h.hu
  · change ContinuousOn (fun x => c0 * v x) (closure Ω)
    exact continuousOn_const.mul h.hv
  · change IsH01Poisson Ω _ (fun x => c0 * u x)
    apply isH01Poisson_source_congr hΩ (isH01Poisson_smul hΩ h.hPu c0)
    intro x _
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum :
        c0 * (∑ i, c i * q i x) = ∑ i, (c0 * c i) * q i x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [mul_add, mul_add, hsum]
    ring
  · change IsH01Poisson Ω _ (fun x => c0 * v x)
    apply isH01Poisson_source_congr hΩ (isH01Poisson_smul hΩ h.hPv c0)
    intro x _
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum :
        c0 * (∑ i, c i * q i x) = ∑ i, (c0 * c i) * q i x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [mul_add, mul_add, hsum]
    ring
  · intro i
    have he :
        (fun x => q i x * ((c0 • u) x + (c0 • v) x)) =
          (fun x => c0 * (q i x * (u x + v x))) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, integral_const_mul, h.horth]
    rfl

/-- Finite sums of genuine zero-source solutions, with closed representatives.
The extension is used only through its values on the domain closure. -/
theorem ContinuousPrescribedCoupledSolution.closed_sum
    {ι κ : Type*} [Fintype ι]
    {Ω : Set E} {a b : E → ℝ} {q : ι → E → ℝ}
    (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hq : ∀ i, ContinuousOn (q i) (closure Ω))
    (hzero : ContinuousPrescribedCoupledSolution Ω a b q
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0)
    (W : κ → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ))
    (R : κ → ι → ℝ)
    (hW : ∀ j, ContinuousPrescribedCoupledSolution Ω a b q
      (fun _ => 0) (fun _ => 0)
      (closedDatumExtension (W j).1.1)
      (closedDatumExtension (W j).1.2) (W j).2 (R j))
    (s : Finset κ) :
    ContinuousPrescribedCoupledSolution Ω a b q
      (fun _ => 0) (fun _ => 0)
      (closedDatumExtension (∑ j ∈ s, W j).1.1)
      (closedDatumExtension (∑ j ∈ s, W j).1.2)
      (∑ j ∈ s, W j).2 (∑ j ∈ s, R j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hzero.congr hΩ
        (fun _ _ => rfl) (fun _ _ => rfl)
        (by
          intro x hx
          simp [closedDatumExtension_apply _ x hx])
        (by
          intro x hx
          simp [closedDatumExtension_apply _ x hx])
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hW j).add hΩ hb hq ih).congr hΩ
        (by intro x _; simp)
        (by intro x _; simp)
        (by
          intro x hx
          simp [closedDatumExtension_apply _ x hx, Pi.add_apply])
        (by
          intro x hx
          simp [closedDatumExtension_apply _ x hx, Pi.add_apply])

/-- Extend an actual zero-moment solution operator by finitely many actual
solutions carrying the coordinate moments. -/
theorem prescribed_closed_operator_of_zero_and_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (a b : E → ℝ) (q : ι → E → ℝ)
    (hq : ∀ i, ContinuousOn (q i) (closure Ω))
    (J : ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) →L[ℝ]
      (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ)))
    (hJ : ∀ f : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      ContinuousPrescribedCoupledSolution Ω a b q
        (closedDatumExtension f.1) (closedDatumExtension f.2)
        (closedDatumExtension (J f).1.1)
        (closedDatumExtension (J f).1.2) (J f).2 0)
    (V : ι → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ))
    (hV : ∀ j, ContinuousPrescribedCoupledSolution Ω a b q
      (fun _ => 0) (fun _ => 0)
      (closedDatumExtension (V j).1.1)
      (closedDatumExtension (V j).1.2) (V j).2 (Pi.single j 1)) :
    ∃ T : (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ)),
      ∀ h : ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ),
        ContinuousPrescribedCoupledSolution Ω a b q
          (closedDatumExtension h.1.1) (closedDatumExtension h.1.2)
          (closedDatumExtension (T h).1.1)
          (closedDatumExtension (T h).1.2) (T h).2 h.2 := by
  classical
  let Y := closure Ω →ᵇ ℝ
  let Z := (Y × Y) × (ι → ℝ)
  let T : Z →L[ℝ] Z :=
    J.comp (ContinuousLinearMap.fst ℝ (Y × Y) (ι → ℝ)) +
      ∑ j : ι,
        ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (Y × Y) (ι → ℝ))).smulRight (V j)
  have hT (h : Z) : T h = J h.1 + ∑ j : ι, h.2 j • V j := by
    dsimp only [T]
    change J h.1 +
      (∑ j : ι,
        ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (Y × Y) (ι → ℝ))).smulRight (V j)) h = _
    rw [_root_.sum_apply]
    congr 1
  have hjzero :
      ContinuousPrescribedCoupledSolution Ω a b q
        (closedDatumExtension (0 : Y)) (closedDatumExtension (0 : Y))
        (closedDatumExtension (0 : Y)) (closedDatumExtension (0 : Y))
        (0 : ι → ℝ) 0 := by
    simpa only [J.map_zero, Prod.fst_zero, Prod.snd_zero] using hJ (0 : Y × Y)
  have hzero :
      ContinuousPrescribedCoupledSolution Ω a b q
        (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (0 : ι → ℝ) 0 := by
    have hs := hjzero.smul hΩ (0 : ℝ)
    have hs' :
        ContinuousPrescribedCoupledSolution Ω a b q
          (0 : E → ℝ) (0 : E → ℝ)
          (0 : E → ℝ) (0 : E → ℝ) (0 : ι → ℝ) 0 := by
      simpa only [zero_smul] using hs
    exact hs'.congr hΩ
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨T, ?_⟩
  intro h
  let W : ι → Z := fun j => h.2 j • V j
  let R : ι → ι → ℝ := fun j => h.2 j • Pi.single j 1
  have hW : ∀ j, ContinuousPrescribedCoupledSolution Ω a b q
      (fun _ => 0) (fun _ => 0)
      (closedDatumExtension (W j).1.1)
      (closedDatumExtension (W j).1.2) (W j).2 (R j) := by
    intro j
    have hs := (hV j).smul hΩ (h.2 j)
    exact hs.congr hΩ
      (by intro x _; simp)
      (by intro x _; simp)
      (by
        intro x hx
        change h.2 j * closedDatumExtension (V j).1.1 x =
          closedDatumExtension (h.2 j • (V j).1.1) x
        rw [closedDatumExtension_apply _ x hx,
          closedDatumExtension_apply _ x hx]
        rfl)
      (by
        intro x hx
        change h.2 j * closedDatumExtension (V j).1.2 x =
          closedDatumExtension (h.2 j • (V j).1.2) x
        rw [closedDatumExtension_apply _ x hx,
          closedDatumExtension_apply _ x hx]
        rfl)
  have hsum := ContinuousPrescribedCoupledSolution.closed_sum
    hΩ hb hq hzero W R hW Finset.univ
  have hmoment : (∑ j : ι, R j) = h.2 := by
    ext i
    simp [R, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [hmoment] at hsum
  have hs := (hJ h.1).add hΩ hb hq hsum
  dsimp only [W] at hs
  rw [hT h]
  simpa only [Prod.snd_add, add_zero, zero_add] using
    hs.congr hΩ
      (by intro x _; simp)
      (by intro x _; simp)
      (by
        intro x hx
        simp [closedDatumExtension_apply _ x hx, Pi.add_apply])
      (by
        intro x hx
        simp [closedDatumExtension_apply _ x hx, Pi.add_apply])

end RadialPower.ProjectedLinear
