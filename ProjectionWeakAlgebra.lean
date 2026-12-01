import ProjectionWeakPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace RadialPower.ProjectionWeak

theorem IsWeakHarmonic.add {Ω : Set Plane} (hΩ : IsOpen Ω)
    {u v : Plane → ℝ} (hu : IsWeakHarmonic Ω u) (hv : IsWeakHarmonic Ω v) :
    IsWeakHarmonic Ω (fun x => u x+v x) := by
  let wu := DeGiorgi.MemW1p.someWitness hu.1
  let wv := DeGiorgi.MemW1p.someWitness hv.1
  refine ⟨(wu.add wv).memW1p,?_⟩
  intro w φ hφ wφ
  rw [← identityCoeff_bilinear,
    DeGiorgi.bilinFormOfCoeff_eq_left hΩ (identityCoeff Ω) w (wu.add wv) wφ,
    DeGiorgi.bilinFormOfCoeff_add_left,identityCoeff_bilinear,identityCoeff_bilinear,
    hu.2 wu φ hφ wφ,hv.2 wv φ hφ wφ,add_zero]

theorem IsWeakHarmonic.smul {Ω : Set Plane} (hΩ : IsOpen Ω)
    {u : Plane → ℝ} (hu : IsWeakHarmonic Ω u) (c : ℝ) :
    IsWeakHarmonic Ω (fun x => c*u x) := by
  let wu := DeGiorgi.MemW1p.someWitness hu.1
  refine ⟨(wu.smul c).memW1p,?_⟩
  intro w φ hφ wφ
  rw [← identityCoeff_bilinear,
    DeGiorgi.bilinFormOfCoeff_eq_left hΩ (identityCoeff Ω) w (wu.smul c) wφ,
    DeGiorgi.bilinFormOfCoeff_smul_left,identityCoeff_bilinear,
    hu.2 wu φ hφ wφ,mul_zero]

theorem isWeakHarmonic_const {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (c : ℝ) :
    IsWeakHarmonic Ω (fun _ : Plane => c) := by
  let wc := contDiffWitness hΩ hΩb
    (contDiff_const : ContDiff ℝ 1 (fun _ : Plane => c))
  refine ⟨wc.memW1p,?_⟩
  intro w φ hφ wφ
  rw [← identityCoeff_bilinear,
    DeGiorgi.bilinFormOfCoeff_eq_left hΩ (identityCoeff Ω) w wc wφ,
    identityCoeff_bilinear]
  have hz : wc.weakGrad = fun _ : Plane => 0 := by
    funext x
    ext i
    simp [wc,contDiffWitness,DeGiorgi.smoothGradField]
  simp only [hz,inner_zero_left,integral_zero]

/-- Changing a boundary lifting by an actual H01 function leaves its
weak harmonic replacement unchanged almost everywhere. -/
theorem weak_replacement_change_datum {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f g h k : Plane → ℝ} (hg : DeGiorgi.MemW1p 2 g Ω)
    (hh : IsWeakHarmonic Ω h) (hk : IsWeakHarmonic Ω k)
    (hhf : DeGiorgi.MemH01 (fun x => h x-f x) Ω)
    (hkg : DeGiorgi.MemH01 (fun x => k x-g x) Ω)
    (hfg : DeGiorgi.MemH01 (fun x => f x-g x) Ω) :
    h =ᵐ[volume.restrict Ω] k := by
  have hhg : DeGiorgi.MemH01 (fun x => h x-g x) Ω := by
    convert hhf.add hfg using 1
    ext x
    ring
  exact DeGiorgi.aHarmonic_replacement_unique (by norm_num : 2 ≤ 2) hΩ hΩb
    (identityCoeff Ω) hg (isWeakHarmonic_iff_identity_solution.mp hh) hhg
    (isWeakHarmonic_iff_identity_solution.mp hk) hkg

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.IsWeakHarmonic.add
#print axioms RadialPower.ProjectionWeak.IsWeakHarmonic.smul
#print axioms RadialPower.ProjectionWeak.isWeakHarmonic_const
#print axioms RadialPower.ProjectionWeak.weak_replacement_change_datum
