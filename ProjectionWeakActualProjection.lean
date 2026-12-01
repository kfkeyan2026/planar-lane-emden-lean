import ProjectionWeakPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace RadialPower.ProjectionCell
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak

/-- The actual zero-boundary difference satisfies the weak Poisson equation
of its original datum, for every Sobolev witness and smooth compact test. -/
theorem harmonic_replacement_difference_poisson {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u h : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hh : IsWeakHarmonic Ω h)
    (htrace : DeGiorgi.MemH01 (fun x => h x-u x) Ω) :
    DeGiorgi.MemH01 (fun x => u x-h x) Ω ∧
    ∀ (hw : DeGiorgi.MemW1pWitness 2 (fun x => u x-h x) Ω)
      (φ : Plane → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
        ∫ x in Ω, (-Laplacian.laplacian u x)*φ x := by
  constructor
  · simpa only [neg_mul, one_mul, neg_sub] using htrace.smul (-1)
  intro hw φ hφ
  let hu₁ := contDiffWitness hΩ hΩb (hu.of_le (by norm_num))
  let hh₁ := DeGiorgi.MemW1p.someWitness hh.1
  let hφ₁ := DeGiorgi.smoothTestWitness hΩ hφ
  let hsub_add := hu₁.add (hh₁.smul (-1))
  let hsub : DeGiorgi.MemW1pWitness 2 (fun x => u x-h x) Ω := {
    memLp := by simpa only [neg_mul, one_mul, sub_eq_add_neg] using hsub_add.memLp
    weakGrad := hsub_add.weakGrad
    weakGrad_component_memLp := hsub_add.weakGrad_component_memLp
    isWeakGrad := by
      simpa only [neg_mul, one_mul, sub_eq_add_neg] using hsub_add.isWeakGrad }
  have hzero : DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hh₁ hφ₁ = 0 := by
    rw [identityCoeff_bilinear]
    exact hh.2 hh₁ φ (DeGiorgi.smoothTest_memH01 hΩ hφ) hφ₁
  calc
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hw hφ₁ :=
      (identityCoeff_bilinear hw hφ₁).symm
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hsub hφ₁ :=
      DeGiorgi.bilinFormOfCoeff_eq_left hΩ _ hw hsub hφ₁
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hsub_add hφ₁ := rfl
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hu₁ hφ₁ +
        (-1)*DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hh₁ hφ₁ := by
      rw [DeGiorgi.bilinFormOfCoeff_add_left,DeGiorgi.bilinFormOfCoeff_smul_left]
    _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hu₁ hφ₁ := by rw [hzero]; ring
    _ = _ := by
      rw [identityCoeff_bilinear]
      exact witness_laplacian_test hΩ hΩb hu hu₁ hφ

/-- The manuscript's actual two physical cells have genuine H01 projections
whose distributional forcing terms are the original positive-part powers. -/
theorem actual_physical_cells_weak_poisson {Ω : Set Plane}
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
      DeGiorgi.MemH01 (fun x => U x-hU x) Ω ∧
      DeGiorgi.MemH01 (fun x => V x-hV x) Ω ∧
      (∀ (hw : DeGiorgi.MemW1pWitness 2 (fun x => U x-hU x) Ω)
        (φ : Plane → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
        (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
          ∫ x in Ω, (max (V x) 0)^p*φ x) ∧
      (∀ (hw : DeGiorgi.MemW1pWitness 2 (fun x => V x-hV x) Ω)
        (φ : Plane → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
        (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
          ∫ x in Ω, (max (U x) 0)^q*φ x) := by
  dsimp only
  obtain ⟨hU,hV,hHU,hHV,hTU,hTV,_,_⟩ :=
    actual_physical_cells_weak_dirichlet hΩ hΩb a hp hq L ξ
  obtain ⟨hcu,hcv,heq⟩ := actual_defined_physical_cells a hp hq L ξ
  obtain ⟨hpu,hue⟩ := harmonic_replacement_difference_poisson hΩ hΩb hcu hHU hTU
  obtain ⟨hpv,hve⟩ := harmonic_replacement_difference_poisson hΩ hΩb hcv hHV hTV
  refine ⟨hU,hV,hHU,hHV,hpu,hpv,?_,?_⟩
  · intro hw φ hφ
    rw [hue hw φ hφ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun z => z*φ x) (heq x).1
  · intro hw φ hφ
    rw [hve hw φ hφ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun z => z*φ x) (heq x).2

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.harmonic_replacement_difference_poisson
#print axioms RadialPower.ProjectionWeak.actual_physical_cells_weak_poisson
