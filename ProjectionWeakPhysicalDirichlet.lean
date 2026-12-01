import ProjectionWeakSobolev
import ProjectionIdentityCoeff
import ProjectionAmplitudes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory RadialPower.ProjectionCell
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace RadialPower.ProjectionWeak

/-- The literal weak Laplace equation, with no unspecified coefficient field. -/
def IsWeakHarmonic (Ω : Set Plane) (h : Plane → ℝ) : Prop :=
  DeGiorgi.MemW1p 2 h Ω ∧
  ∀ (hh : DeGiorgi.MemW1pWitness 2 h Ω) (φ : Plane → ℝ),
    DeGiorgi.MemH01 φ Ω → ∀ (hφ : DeGiorgi.MemW1pWitness 2 φ Ω),
    (∫ x in Ω, ⟪hh.weakGrad x, hφ.weakGrad x⟫_ℝ) = 0

theorem isWeakHarmonic_iff_identity_solution {Ω : Set Plane} {h : Plane → ℝ} :
    IsWeakHarmonic Ω h ↔ DeGiorgi.IsHomogeneousWeakSolution (identityCoeff Ω) h := by
  simp only [IsWeakHarmonic,DeGiorgi.IsHomogeneousWeakSolution,identityCoeff_bilinear]

/-- A genuine weak harmonic replacement of C1 data exists and is unique a.e.
The zero-trace conclusion is the actual H01 approximation predicate. -/
theorem weak_harmonic_replacement_of_contDiff_one {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) :
    ∃ h : Plane → ℝ, IsWeakHarmonic Ω h ∧
      DeGiorgi.MemW01p 2 (fun x => h x-u x) Ω ∧
      ∀ g : Plane → ℝ, IsWeakHarmonic Ω g →
        DeGiorgi.MemW01p 2 (fun x => g x-u x) Ω →
        h =ᵐ[volume.restrict Ω] g := by
  have hw := contDiff_one_memW1p_two hΩ hΩb hu
  obtain ⟨h,hh,htrace⟩ := DeGiorgi.aHarmonic_replacement_exists
    (by norm_num : 2 ≤ 2) hΩ hΩb (identityCoeff Ω) hw
  refine ⟨h,isWeakHarmonic_iff_identity_solution.mpr hh,htrace,?_⟩
  intro g hg hgtrace
  exact DeGiorgi.aHarmonic_replacement_unique (by norm_num : 2 ≤ 2)
    hΩ hΩb (identityCoeff Ω) hw hh htrace
    (isWeakHarmonic_iff_identity_solution.mp hg) hgtrace

/-- The actual globally C2 physical cells provide their own Sobolev data;
neither a coefficient field nor Sobolev membership is an input here. -/
theorem actual_physical_cells_weak_dirichlet {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p q s : ℝ} (a : PowerSolution p q s) (hp : 1 < p) (hq : 1 < q)
    (L : ℝ) (ξ : Plane) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    let U := fun x : Plane => (A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    ∃ hU hV : Plane → ℝ,
      IsWeakHarmonic Ω hU ∧ IsWeakHarmonic Ω hV ∧
      DeGiorgi.MemW01p 2 (fun x => hU x-U x) Ω ∧
      DeGiorgi.MemW01p 2 (fun x => hV x-V x) Ω ∧
      (∀ g : Plane → ℝ, IsWeakHarmonic Ω g →
        DeGiorgi.MemW01p 2 (fun x => g x-U x) Ω → hU =ᵐ[volume.restrict Ω] g) ∧
      (∀ g : Plane → ℝ, IsWeakHarmonic Ω g →
        DeGiorgi.MemW01p 2 (fun x => g x-V x) Ω → hV =ᵐ[volume.restrict Ω] g) := by
  dsimp only
  obtain ⟨hU,hV,_⟩ := actual_defined_physical_cells a hp hq L ξ
  obtain ⟨u,hu,hutrace,huunique⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hΩb
    (hU.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  obtain ⟨v,hv,hvtrace,hvunique⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hΩb
    (hV.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  exact ⟨u,v,hu,hv,hutrace,hvtrace,huunique,hvunique⟩

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.contDiff_one_memW1p_two
#print axioms RadialPower.ProjectionWeak.weak_harmonic_replacement_of_contDiff_one
#print axioms RadialPower.ProjectionWeak.actual_physical_cells_weak_dirichlet
