import RadialShootingPlanar
import RadialEntirePlaneMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

namespace PlanarEntireSolution

/-- The manuscript's normalized physical masses, defined by actual
two-dimensional Lebesgue integrals. -/
def massA (sol : PlanarEntireSolution) : ℝ := (1/(2*Real.pi))*(∫ x,Real.exp (sol.v x))
def massB (sol : PlanarEntireSolution) : ℝ := (1/(2*Real.pi))*(∫ x,Real.exp (sol.u x))
def HasFiniteMass (sol : PlanarEntireSolution) : Prop :=
  Integrable (fun x => Real.exp (sol.u x)) ∧ Integrable (fun x => Real.exp (sol.v x))

theorem toRadial_mass_identity (sol : PlanarEntireSolution) :
    sol.massA=sol.toRadial.massA ∧ sol.massB=sol.toRadial.massB := by
  let e : KernelPlane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have hpi : Real.pi≠0 := Real.pi_pos.ne'
  constructor
  · change (1/(2*Real.pi))*(∫ x,Real.exp (sol.v x))=
      ∫ r in Ioi 0,r*Real.exp (rayProfile sol.v e r)
    rw [entire_radial_exp_integral sol.radial_v he]
    field_simp
  · change (1/(2*Real.pi))*(∫ x,Real.exp (sol.u x))=
      ∫ r in Ioi 0,r*Real.exp (rayProfile sol.u e r)
    rw [entire_radial_exp_integral sol.radial_u he]
    field_simp

theorem finiteMass_toRadial_iff (sol : PlanarEntireSolution) :
    sol.HasFiniteMass ↔ sol.toRadial.HasFiniteMass := by
  let e : KernelPlane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  exact and_congr (entire_radial_exp_integrable_iff sol.radial_u he)
    (entire_radial_exp_integrable_iff sol.radial_v he)

theorem normalized_unique (sol : PlanarEntireSolution) (hf : sol.HasFiniteMass)
    (h0 : sol.v 0=0) {k : ℝ} (hratio : sol.massA/sol.massB=k) :
    0<k ∧ ∀ x : KernelPlane,
      sol.u x=(globalSolution (massRatioParameter globalSolution k)).u ‖x‖ ∧
      sol.v x=(globalSolution (massRatioParameter globalSolution k)).v ‖x‖ := by
  have hfinite := sol.finiteMass_toRadial_iff.mp hf
  have hzero : sol.toRadial.v 0=0 := by
    have hh := (sol.toRadial_profiles 0).2
    simpa only [norm_zero,h0] using hh
  have hratioR : sol.toRadial.massA/sol.toRadial.massB=k := by
    rwa [sol.toRadial_mass_identity.1,sol.toRadial_mass_identity.2] at hratio
  have hh := sol.toRadial.normalized_ratio_unique hfinite hzero hratioR
  refine ⟨hh.1,fun x => ?_⟩
  have hx := hh.2 ‖x‖ (norm_nonneg x)
  rwa [(sol.toRadial_profiles x).1,(sol.toRadial_profiles x).2] at hx

theorem prescribed_mass_unique_dilation (sol₁ sol₂ : PlanarEntireSolution)
    (hf₁ : sol₁.HasFiniteMass) (hf₂ : sol₂.HasFiniteMass)
    (hA : sol₁.massA=sol₂.massA) (hB : sol₁.massB=sol₂.massB) :
    ∃ t : ℝ, 0<t ∧ ∀ x : KernelPlane,
      sol₂.u x=sol₁.u (t • x)+2*Real.log t ∧
      sol₂.v x=sol₁.v (t • x)+2*Real.log t := by
  have hAr : sol₁.toRadial.massA=sol₂.toRadial.massA := by
    rwa [sol₁.toRadial_mass_identity.1,sol₂.toRadial_mass_identity.1] at hA
  have hBr : sol₁.toRadial.massB=sol₂.toRadial.massB := by
    rwa [sol₁.toRadial_mass_identity.2,sol₂.toRadial_mass_identity.2] at hB
  obtain ⟨t,ht,hprofile⟩ := sol₁.toRadial.prescribed_mass_unique_dilation sol₂.toRadial
    (sol₁.finiteMass_toRadial_iff.mp hf₁) (sol₂.finiteMass_toRadial_iff.mp hf₂) hAr hBr
  refine ⟨t,ht,fun x => ?_⟩
  have hh := hprofile ‖x‖ (norm_nonneg x)
  have hp := sol₁.toRadial_profiles (t • x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hp
  rwa [(sol₂.toRadial_profiles x).1,(sol₂.toRadial_profiles x).2,hp.1,hp.2] at hh

end PlanarEntireSolution

theorem Solution.toPlanarEntire_masses {s : ℝ} (sol : Solution s) :
    sol.toPlanarEntire.massA=(∫ r in Ioi 0,r*Real.exp (sol.v r)) ∧
    sol.toPlanarEntire.massB=(∫ r in Ioi 0,r*Real.exp (sol.u r)) := by
  have hpi : Real.pi≠0 := Real.pi_pos.ne'
  constructor
  · change (1/(2*Real.pi))*(∫ x : KernelPlane,Real.exp (sol.v ‖x‖))=_
    rw [entire_plane_radial_integral (fun r => Real.exp (sol.v r))]
    field_simp
  · change (1/(2*Real.pi))*(∫ x : KernelPlane,Real.exp (sol.u ‖x‖))=_
    rw [entire_plane_radial_integral (fun r => Real.exp (sol.u r))]
    field_simp

theorem Solution.toPlanarEntire_finite_iff {s : ℝ} (sol : Solution s) :
    sol.toPlanarEntire.HasFiniteMass ↔ FiniteMass sol :=
  and_congr (entire_plane_radial_integrable_iff (fun r => Real.exp (sol.u r)))
    (entire_plane_radial_integrable_iff (fun r => Real.exp (sol.v r)))

/-- The plane-PDE completion of Proposition 2.6. Together with the
unconditional `manuscript_mass_coordinate` it supplies the actual entire
C2 solutions, the original two-dimensional finite masses, uniqueness
among all normalized radial plane-PDE solutions, and common planar
dilation uniqueness for arbitrary prescribed finite physical masses. -/
theorem manuscript_planar_mass_coordinate :
    (∀ k>0, ∃ sol : PlanarEntireSolution,
      sol.HasFiniteMass ∧ sol.v 0=0 ∧
      sol.massA=2*(1+k) ∧ sol.massB=2*(1+1/k) ∧ sol.massA/sol.massB=k ∧
      (∀ x, sol.u x=(globalSolution (massRatioParameter globalSolution k)).u ‖x‖ ∧
        sol.v x=(globalSolution (massRatioParameter globalSolution k)).v ‖x‖) ∧
      (∀ other : PlanarEntireSolution, other.HasFiniteMass → other.v 0=0 →
        other.massA/other.massB=k → ∀ x, other.u x=sol.u x ∧ other.v x=sol.v x)) ∧
    (∀ sol₁ sol₂ : PlanarEntireSolution,
      sol₁.HasFiniteMass → sol₂.HasFiniteMass →
      sol₁.massA=sol₂.massA → sol₁.massB=sol₂.massB →
      ∃ t : ℝ, 0<t ∧ ∀ x : KernelPlane,
        sol₂.u x=sol₁.u (t • x)+2*Real.log t ∧
        sol₂.v x=sol₁.v (t • x)+2*Real.log t) := by
  constructor
  · intro k hk
    let base := globalSolution (massRatioParameter globalSolution k)
    have hs := massRatioParameter_spec globalSolution hk
    have hm := massRatioParameter_masses globalSolution hk
    have hA : base.toPlanarEntire.massA=shootingMassA globalSolution (massRatioParameter globalSolution k) :=
      base.toPlanarEntire_masses.1
    have hB : base.toPlanarEntire.massB=shootingMassB globalSolution (massRatioParameter globalSolution k) :=
      base.toPlanarEntire_masses.2
    refine ⟨base.toPlanarEntire,base.toPlanarEntire_finite_iff.mpr hs.1,?_,
      hA.trans hm.1,hB.trans hm.2,?_,fun _ => ⟨rfl,rfl⟩,?_⟩
    · simpa only [Solution.toPlanarEntire,norm_zero] using base.initial_v
    · rw [hA,hB]
      exact hs.2
    · intro other hf h0 hr
      exact (other.normalized_unique hf h0 hr).2
  · intro sol₁ sol₂ hf₁ hf₂ hA hB
    exact sol₁.prescribed_mass_unique_dilation sol₂ hf₁ hf₂ hA hB

end RadialShooting

#print axioms RadialShooting.PlanarEntireSolution.finiteMass_toRadial_iff
#print axioms RadialShooting.PlanarEntireSolution.normalized_unique
#print axioms RadialShooting.PlanarEntireSolution.prescribed_mass_unique_dilation
#print axioms RadialShooting.manuscript_planar_mass_coordinate
