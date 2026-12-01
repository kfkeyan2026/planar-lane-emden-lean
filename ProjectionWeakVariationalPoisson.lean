import ProjectionWeakH01Tests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace RadialPower.ProjectionCell
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak

/-- The actual zero-boundary Poisson equation, tested against every H01 function,
with genuine forcing integrability and arbitrary weak-gradient witnesses. -/
def IsH01Poisson (Ω : Set Plane) (f P : Plane → ℝ) : Prop :=
  DeGiorgi.MemH01 P Ω ∧
  ∀ (hw : DeGiorgi.MemW1pWitness 2 P Ω) (φ : Plane → ℝ),
    DeGiorgi.MemH01 φ Ω → ∀ (hφ : DeGiorgi.MemW1pWitness 2 φ Ω),
      IntegrableOn (fun x => f x*φ x) Ω ∧
      (∫ x in Ω, ⟪hw.weakGrad x,hφ.weakGrad x⟫_ℝ) = ∫ x in Ω, f x*φ x

theorem isH01Poisson_of_compact_tests {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f P : Plane → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hP : DeGiorgi.MemH01 P Ω)
    (htest : ∀ (hw : DeGiorgi.MemW1pWitness 2 P Ω) (φ : Plane → ℝ),
      DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪hw.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ) =
        ∫ x in Ω, f x*φ x) : IsH01Poisson Ω f P := by
  refine ⟨hP,?_⟩
  intro hw φ hφ hφw
  refine ⟨hf.integrable_mul hφw.memLp,?_⟩
  rw [← identityCoeff_bilinear]
  apply l2_forcing_extends_to_h01 hΩ (identityCoeff Ω) hf hw
    (fun hψ => ?_) φ hφ hφw
  rw [identityCoeff_bilinear]
  exact htest hw _ hψ

theorem IsH01Poisson.ae_unique {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f P Q : Plane → ℝ}
    (hP : IsH01Poisson Ω f P) (hQ : IsH01Poisson Ω f Q) :
    P =ᵐ[volume.restrict Ω] Q := by
  let hpw := DeGiorgi.MemW1p.someWitness hP.1.1
  let hqw := DeGiorgi.MemW1p.someWitness hQ.1.1
  apply h01_poisson_compact_test_unique hΩ hΩb hP.1 hQ.1 hpw hqw
  · intro φ hφ
    exact (hP.2 hpw φ (DeGiorgi.smoothTest_memH01 hΩ hφ)
      (DeGiorgi.smoothTestWitness hΩ hφ)).2
  · intro φ hφ
    exact (hQ.2 hqw φ (DeGiorgi.smoothTest_memH01 hΩ hφ)
      (DeGiorgi.smoothTestWitness hΩ hφ)).2

theorem contDiff_two_variational_projection {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) :
    ∃ P : Plane → ℝ, IsH01Poisson Ω (fun x => -Laplacian.laplacian u x) P ∧
      ∀ Q : Plane → ℝ, IsH01Poisson Ω (fun x => -Laplacian.laplacian u x) Q →
        P =ᵐ[volume.restrict Ω] Q := by
  have hc : Continuous (Laplacian.laplacian u) :=
    continuous_iff_continuousAt.mpr fun _ => hu.contDiffAt.continuousAt_laplacian
  have hf := continuous_memLp_two_bounded hΩ hΩb hc.neg
  obtain ⟨P,hP,hEq,_⟩ := (contDiff_two_weak_projection_exists_unique hΩ hΩb hu).2
  have hh := isH01Poisson_of_compact_tests hΩ hf hP hEq
  exact ⟨P,hh,fun Q hQ => hh.ae_unique hΩ hΩb hQ⟩

/-- The literal physical sources determine genuine variational H01 projections,
without a Sobolev assumption or an assumed source integrability hypothesis. -/
theorem actual_physical_cells_variational_projection {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p q s : ℝ} (a : PowerSolution p q s) (hp : 1 < p) (hq : 1 < q)
    (L : ℝ) (ξ : Plane) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    let U := fun x : Plane => (A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    ∃ PU PV : Plane → ℝ,
      IsH01Poisson Ω (fun x => (max (V x) 0)^p) PU ∧
      IsH01Poisson Ω (fun x => (max (U x) 0)^q) PV ∧
      (∀ Q, IsH01Poisson Ω (fun x => (max (V x) 0)^p) Q → PU =ᵐ[volume.restrict Ω] Q) ∧
      (∀ Q, IsH01Poisson Ω (fun x => (max (U x) 0)^q) Q → PV =ᵐ[volume.restrict Ω] Q) := by
  dsimp only
  obtain ⟨hu,hv,heq⟩ := actual_defined_physical_cells a hp hq L ξ
  obtain ⟨PU,hPU,_⟩ := contDiff_two_variational_projection hΩ hΩb hu
  obtain ⟨PV,hPV,_⟩ := contDiff_two_variational_projection hΩ hΩb hv
  have heU : (fun x => -Laplacian.laplacian
      (fun y : Plane => (amplitudeU p q L/q)*(q+a.u ((Real.exp (-L))⁻¹*‖y-ξ‖))) x) =
      (fun x : Plane => (max ((amplitudeV p q L/p)*(p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))) 0)^p) :=
    funext fun x => (heq x).1
  have heV : (fun x => -Laplacian.laplacian
      (fun y : Plane => (amplitudeV p q L/p)*(p+a.v ((Real.exp (-L))⁻¹*‖y-ξ‖))) x) =
      (fun x : Plane => (max ((amplitudeU p q L/q)*(q+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))) 0)^q) :=
    funext fun x => (heq x).2
  rw [heU] at hPU
  rw [heV] at hPV
  exact ⟨PU,PV,hPU,hPV,fun Q hQ => hPU.ae_unique hΩ hΩb hQ,
    fun Q hQ => hPV.ae_unique hΩ hΩb hQ⟩

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.actual_physical_cells_variational_projection
