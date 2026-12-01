import ProjectionWeakPoissonUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace RadialPower.ProjectionCell
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak

/-- A genuine, a.e.-unique H01 Dirichlet projection of every global C2 datum.
The displayed Laplacian forcing is integrable against every compact test. -/
theorem contDiff_two_weak_projection_exists_unique {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) :
    (∀ (φ : Plane → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      IntegrableOn (fun x => (-Laplacian.laplacian u x)*φ x) Ω) ∧
    ∃ P : Plane → ℝ, DeGiorgi.MemH01 P Ω ∧
      (∀ (hw : DeGiorgi.MemW1pWitness 2 P Ω) (φ : Plane → ℝ),
        DeGiorgi.IsSmoothTestOn Ω φ →
        (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
          ∫ x in Ω, (-Laplacian.laplacian u x)*φ x) ∧
      ∀ Q : Plane → ℝ, DeGiorgi.MemH01 Q Ω →
        (∀ (hw : DeGiorgi.MemW1pWitness 2 Q Ω) (φ : Plane → ℝ),
          DeGiorgi.IsSmoothTestOn Ω φ →
          (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
            ∫ x in Ω, (-Laplacian.laplacian u x)*φ x) →
        P =ᵐ[volume.restrict Ω] Q := by
  constructor
  · intro φ hφ
    have hc : Continuous (Laplacian.laplacian u) :=
      continuous_iff_continuousAt.mpr fun _ => hu.contDiffAt.continuousAt_laplacian
    exact (hc.neg.mul hφ.1.continuous).integrable_of_hasCompactSupport
      hφ.2.1.mul_left |>.integrableOn
  obtain ⟨h,hh,htrace,_⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hΩb
    (hu.of_le (by norm_num))
  obtain ⟨hP,hEq⟩ := harmonic_replacement_difference_poisson hΩ hΩb hu hh htrace
  refine ⟨fun x => u x-h x,hP,hEq,?_⟩
  intro Q hQ hQeq
  exact h01_poisson_compact_test_unique hΩ hΩb hP hQ
    (DeGiorgi.MemW1p.someWitness hP.1) (DeGiorgi.MemW1p.someWitness hQ.1)
    (hEq _) (hQeq _)

/-- The actual physical positive-part sources, including their integrability,
determine their H01 projections uniquely up to a.e. equality. -/
theorem actual_physical_cells_weak_poisson_unique {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p q s : ℝ} (a : PowerSolution p q s) (hp : 1 < p) (hq : 1 < q)
    (L : ℝ) (ξ : Plane) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    let U := fun x : Plane => (A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    ∀ f ∈ ({(fun x => (max (V x) 0)^p), (fun x => (max (U x) 0)^q)} : Set (Plane → ℝ)),
      (∀ (φ : Plane → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
        IntegrableOn (fun x => f x*φ x) Ω) ∧
      ∃ P : Plane → ℝ, DeGiorgi.MemH01 P Ω ∧
        (∀ (hw : DeGiorgi.MemW1pWitness 2 P Ω) (φ : Plane → ℝ),
          DeGiorgi.IsSmoothTestOn Ω φ →
          (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
            ∫ x in Ω, f x*φ x) ∧
        ∀ Q : Plane → ℝ, DeGiorgi.MemH01 Q Ω →
          (∀ (hw : DeGiorgi.MemW1pWitness 2 Q Ω) (φ : Plane → ℝ),
            DeGiorgi.IsSmoothTestOn Ω φ →
            (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
              ∫ x in Ω, f x*φ x) → P =ᵐ[volume.restrict Ω] Q := by
  dsimp only
  obtain ⟨hu,hv,heq⟩ := actual_defined_physical_cells a hp hq L ξ
  intro f hf
  rcases Set.mem_insert_iff.mp hf with rfl | hf
  · have he : (fun x => -Laplacian.laplacian
        (fun y : Plane => (amplitudeU p q L/q)*(q+a.u ((Real.exp (-L))⁻¹*‖y-ξ‖))) x) =
        (fun x : Plane => (max ((amplitudeV p q L/p)*(p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))) 0)^p) :=
      funext fun x => (heq x).1
    simpa only [congrFun he] using contDiff_two_weak_projection_exists_unique hΩ hΩb hu
  · rcases Set.mem_singleton_iff.mp hf with rfl
    have he : (fun x => -Laplacian.laplacian
        (fun y : Plane => (amplitudeV p q L/p)*(p+a.v ((Real.exp (-L))⁻¹*‖y-ξ‖))) x) =
        (fun x : Plane => (max ((amplitudeU p q L/q)*(q+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))) 0)^q) :=
      funext fun x => (heq x).2
    simpa only [congrFun he] using contDiff_two_weak_projection_exists_unique hΩ hΩb hv

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.contDiff_two_weak_projection_exists_unique
#print axioms RadialPower.ProjectionWeak.actual_physical_cells_weak_poisson_unique

