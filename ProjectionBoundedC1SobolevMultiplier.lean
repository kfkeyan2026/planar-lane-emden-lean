import ProjectionNormalFluxRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A true bounded C1 coefficient with bounded first derivatives multiplies
an actual W12 witness. Compact support in the ambient plane is not required. -/
def boundedC1MultiplyWitness {Ω : Set E} (hΩ : IsOpen Ω) {u η : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hη : ContDiff ℝ 1 η)
    {K D : ℝ} (hK : ∀ x, |η x| ≤ K)
    (hD : ∀ i x, |(fderiv ℝ η x) (EuclideanSpace.single i 1)| ≤ D) :
    DeGiorgi.MemW1pWitness 2 (fun x => η x*u x) Ω where
  memLp := bounded_continuous_multiplier_memLp hη.continuous hK w.memLp
  weakGrad := fun x => WithLp.toLp 2 (fun i =>
    η x*w.weakGrad x i+(fderiv ℝ η x) (EuclideanSpace.single i 1)*u x)
  weakGrad_component_memLp i :=
    (bounded_continuous_multiplier_memLp hη.continuous hK
      (w.weakGrad_component_memLp i)).add
      (bounded_continuous_multiplier_memLp
        ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) (hD i) w.memLp)
  isWeakGrad i := weakPartial_mul_C1 hΩ (w.isWeakGrad i) hη w.memLp
    (w.weakGrad_component_memLp i)

@[simp] theorem boundedC1MultiplyWitness_gradient {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) (hη : ContDiff ℝ 1 η)
    {K D : ℝ} (hK : ∀ x, |η x| ≤ K)
    (hD : ∀ i x, |(fderiv ℝ η x) (EuclideanSpace.single i 1)| ≤ D) (x : E) (i : Fin d) :
    (boundedC1MultiplyWitness hΩ w hη hK hD).weakGrad x i =
      η x*w.weakGrad x i+(fderiv ℝ η x) (EuclideanSpace.single i 1)*u x := rfl

omit [NeZero d] in
theorem fderiv_coordinate_C1 {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (i j : Fin d) (x : E) :
    (fderiv ℝ (fun y : E => a (y j)) x) (EuclideanSpace.single i 1) =
      if i=j then deriv a (x j) else 0 := by
  have hd := ((ha.differentiable one_ne_zero) (x j)).hasFDerivAt.comp x
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt
  have hd' : HasFDerivAt (fun y : E => a (y j))
      ((fderiv ℝ a (x j)).comp (EuclideanSpace.proj j : E →L[ℝ] ℝ)) x := by
    convert! hd using 1
  rw [hd'.fderiv]
  by_cases hij : i=j
  · subst i
    simp
  · simp [hij,Ne.symm hij]

/-- A compact one-dimensional C1 graph coefficient acts on any selected
coordinate. Its lift is not assumed compactly supported in the plane. -/
def coordinateCompactC1MultiplyWitness {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (j : Fin d) :
    DeGiorgi.MemW1pWitness 2 (fun x => a (x j)*u x) Ω := by
  let K := Classical.choose (ha.continuous.bounded_above_of_compact_support hc)
  have hK := Classical.choose_spec (ha.continuous.bounded_above_of_compact_support hc)
  let D := Classical.choose (ha.continuous_deriv_one.bounded_above_of_compact_support hc.deriv)
  have hD := Classical.choose_spec (ha.continuous_deriv_one.bounded_above_of_compact_support hc.deriv)
  apply boundedC1MultiplyWitness (η := fun x : E => a (x j)) hΩ w (ha.comp (by fun_prop))
    (K := K) (D := max D 0)
  · intro x
    simpa only [K,Real.norm_eq_abs] using hK (x j)
  · intro i x
    rw [fderiv_coordinate_C1 ha]
    split_ifs
    · have hd : |deriv a (x j)| ≤ D := by
        simpa only [D,Real.norm_eq_abs] using hD (x j)
      exact hd.trans (le_max_left _ _)
    · simpa only [abs_zero] using le_max_right D 0

theorem coordinateCompactC1_mul_memW12 {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1p 2 u Ω)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (j : Fin d) :
    DeGiorgi.MemW1p 2 (fun x => a (x j)*u x) Ω :=
  (coordinateCompactC1MultiplyWitness hΩ hu.someWitness ha hc j).memW1p

end RadialPower.ProjectionBoundaryRegularity
