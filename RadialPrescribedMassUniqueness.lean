import RadialMassRatioDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- The actual regular radial system with unrestricted central values.
Only the equations and regular central slopes are data. -/
structure EntireRadialSolution where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  equation_u : RegularEquation u du (fun r => -Real.exp (v r))
  equation_v : RegularEquation v dv (fun r => -Real.exp (u r))
  initial_du : du 0 = 0
  initial_dv : dv 0 = 0

namespace EntireRadialSolution

def massA (sol : EntireRadialSolution) : ℝ := ∫ r in Ioi 0,r*Real.exp (sol.v r)
def massB (sol : EntireRadialSolution) : ℝ := ∫ r in Ioi 0,r*Real.exp (sol.u r)
def HasFiniteMass (sol : EntireRadialSolution) : Prop :=
  IntegrableOn (fun r => r*Real.exp (sol.u r)) (Ioi 0) ∧
  IntegrableOn (fun r => r*Real.exp (sol.v r)) (Ioi 0)

/-- Common dilation makes the second central value zero and preserves
the genuine differential equations. -/
def normalize (sol : EntireRadialSolution) : Solution (sol.u 0-sol.v 0) := by
  let c := sol.v 0
  let a := Real.exp (-c/2)
  have ha : 0 < a := Real.exp_pos _
  have hsource (x : ℝ) : a^2*(-Real.exp x) = -Real.exp (x-c) := by
    dsimp [a]
    rw [shooting_scale_square,sub_eq_add_neg,Real.exp_add]
    ring
  refine { u := fun r => sol.u (a*r)-c
           v := fun r => sol.v (a*r)-c
           du := fun r => a*sol.du (a*r)
           dv := fun r => a*sol.dv (a*r)
           equation_u := ?_
           equation_v := ?_
           initial_u := ?_
           initial_v := ?_
           initial_du := ?_
           initial_dv := ?_ }
  · exact (sol.equation_u.dilate_sub ha c).congr_source (fun r _ => (hsource _).symm)
  · exact (sol.equation_v.dilate_sub ha c).congr_source (fun r _ => (hsource _).symm)
  · simp [c]
  · simp [c]
  · simp [sol.initial_du]
  · simp [sol.initial_dv]

theorem normalized_eq (sol : EntireRadialSolution) (family : ∀ s, Solution s)
    {r : ℝ} (hr : 0 ≤ r) :
    (family (sol.u 0-sol.v 0)).u r = sol.u (Real.exp (-sol.v 0/2)*r)-sol.v 0 ∧
    (family (sol.u 0-sol.v 0)).v r = sol.v (Real.exp (-sol.v 0/2)*r)-sol.v 0 :=
  solution_unique (family (sol.u 0-sol.v 0)) sol.normalize r hr

theorem normalized_masses (sol : EntireRadialSolution) (family : ∀ s, Solution s) :
    shootingMassA family (sol.u 0-sol.v 0) = sol.massA ∧
    shootingMassB family (sol.u 0-sol.v 0) = sol.massB := by
  constructor
  · change (∫ r in Ioi 0,r*Real.exp ((family (sol.u 0-sol.v 0)).v r)) = _
    unfold massA
    rw [←total_mass_scaled sol.v (sol.v 0)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(sol.normalized_eq family hr.le).2]
  · change (∫ r in Ioi 0,r*Real.exp ((family (sol.u 0-sol.v 0)).u r)) = _
    unfold massB
    rw [←total_mass_scaled sol.u (sol.v 0)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(sol.normalized_eq family hr.le).1]

theorem normalized_finite_iff (sol : EntireRadialSolution) (family : ∀ s, Solution s) :
    sol.u 0-sol.v 0 ∈ finiteMassParameters family ↔ sol.HasFiniteMass := by
  have hV : (fun r => r*Real.exp ((family (sol.u 0-sol.v 0)).v r))
      =ᵐ[volume.restrict (Ioi 0)]
      (fun r => r*Real.exp (sol.v (Real.exp (-sol.v 0/2)*r)-sol.v 0)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(sol.normalized_eq family hr.le).2]
  have hU : (fun r => r*Real.exp ((family (sol.u 0-sol.v 0)).u r))
      =ᵐ[volume.restrict (Ioi 0)]
      (fun r => r*Real.exp (sol.u (Real.exp (-sol.v 0/2)*r)-sol.v 0)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(sol.normalized_eq family hr.le).1]
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr ((integrable_congr hU).trans (integrable_mass_scaled_iff _ _))
    ((integrable_congr hV).trans (integrable_mass_scaled_iff _ _))

theorem central_parameter_eq (sol : EntireRadialSolution) (family : ∀ s, Solution s)
    (hf : sol.HasFiniteMass) :
    sol.u 0-sol.v 0 = massRatioParameter family (sol.massA/sol.massB) := by
  have hs := (sol.normalized_finite_iff family).mpr hf
  have hm := sol.normalized_masses family
  have hk : 0 < sol.massA/sol.massB := by
    have hh := shooting_ratio_pos family hs
    simpa only [shootingMassRatio,hm.1,hm.2] using hh
  apply massRatioParameter_unique family hk hs
  exact congrArg₂ (fun a b : ℝ => a/b) hm.1 hm.2

/-- Prescribed actual finite masses determine the normalized central
parameter, before any conclusion about dilation is made. -/
theorem central_parameters_eq (sol₁ sol₂ : EntireRadialSolution)
    (hf₁ : sol₁.HasFiniteMass) (hf₂ : sol₂.HasFiniteMass)
    (hA : sol₁.massA = sol₂.massA) (hB : sol₁.massB = sol₂.massB) :
    sol₁.u 0-sol₁.v 0 = sol₂.u 0-sol₂.v 0 := by
  rw [sol₁.central_parameter_eq globalSolution hf₁,
    sol₂.central_parameter_eq globalSolution hf₂,hA,hB]

/-- An arbitrary normalized finite-mass radial solution is exactly the
actual global shooting solution at the mass-ratio inverse parameter. -/
theorem normalized_ratio_unique (sol : EntireRadialSolution)
    (hf : sol.HasFiniteMass) (h0 : sol.v 0 = 0) {k : ℝ}
    (hk : sol.massA/sol.massB = k) :
    0 < k ∧ ∀ r ≥ 0,
      sol.u r = (globalSolution (massRatioParameter globalSolution k)).u r ∧
      sol.v r = (globalSolution (massRatioParameter globalSolution k)).v r := by
  have hs := (sol.normalized_finite_iff globalSolution).mpr hf
  have hm := sol.normalized_masses globalSolution
  have hp := shooting_ratio_pos globalSolution hs
  have hc := sol.central_parameter_eq globalSolution hf
  rw [hk] at hc
  refine ⟨?_,?_⟩
  · simpa only [shootingMassRatio,hm.1,hm.2,hk] using hp
  · intro r hr
    have hh := sol.normalized_eq globalSolution hr
    rw [hc,h0] at hh
    simp only [neg_zero,zero_div,Real.exp_zero,one_mul,sub_zero] at hh
    exact ⟨hh.1.symm,hh.2.symm⟩

theorem prescribed_ratio_masses (sol : EntireRadialSolution)
    (hf : sol.HasFiniteMass) {k : ℝ} (hk : sol.massA/sol.massB = k) :
    sol.massA = 2*(1+k) ∧ sol.massB = 2*(1+1/k) := by
  have hs := (sol.normalized_finite_iff globalSolution).mpr hf
  have hm := sol.normalized_masses globalSolution
  have hp := shooting_ratio_pos globalSolution hs
  have hk0 : 0 < k := by simpa only [shootingMassRatio,hm.1,hm.2,hk] using hp
  have hc := sol.central_parameter_eq globalSolution hf
  rw [hk] at hc
  rw [hc] at hm
  simpa only [hm.1,hm.2] using massRatioParameter_masses globalSolution hk0

/-- The manuscript's unnormalized uniqueness statement: the same two
finite masses force one common dilation in both components. -/
theorem prescribed_mass_unique_dilation (sol₁ sol₂ : EntireRadialSolution)
    (hf₁ : sol₁.HasFiniteMass) (hf₂ : sol₂.HasFiniteMass)
    (hA : sol₁.massA = sol₂.massA) (hB : sol₁.massB = sol₂.massB) :
    ∃ t : ℝ, 0 < t ∧ ∀ r ≥ 0,
      sol₂.u r = sol₁.u (t*r)+2*Real.log t ∧
      sol₂.v r = sol₁.v (t*r)+2*Real.log t := by
  let t := Real.exp ((sol₂.v 0-sol₁.v 0)/2)
  refine ⟨t,Real.exp_pos _,?_⟩
  intro r hr
  let q := Real.exp (sol₂.v 0/2)*r
  have hq : 0 ≤ q := mul_nonneg (Real.exp_pos _).le hr
  have h1 := sol₁.normalized_eq globalSolution hq
  have h2 := sol₂.normalized_eq globalSolution hq
  rw [sol₁.central_parameters_eq sol₂ hf₁ hf₂ hA hB] at h1
  have he2 : Real.exp (-sol₂.v 0/2)*q = r := by
    dsimp [q]
    rw [←mul_assoc,←Real.exp_add]
    convert! one_mul r using 2
    rw [show -sol₂.v 0/2+sol₂.v 0/2=0 by ring,Real.exp_zero]
  have he1 : Real.exp (-sol₁.v 0/2)*q = t*r := by
    dsimp [q,t]
    rw [←mul_assoc,←Real.exp_add]
    congr 2
    ring
  have ht : 2*Real.log t = sol₂.v 0-sol₁.v 0 := by
    dsimp [t]
    rw [Real.log_exp]
    ring
  rw [he1] at h1
  rw [he2] at h2
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

end EntireRadialSolution
end RadialShooting

#print axioms RadialShooting.EntireRadialSolution.normalize
#print axioms RadialShooting.EntireRadialSolution.normalized_masses
#print axioms RadialShooting.EntireRadialSolution.normalized_finite_iff
#print axioms RadialShooting.EntireRadialSolution.central_parameter_eq
#print axioms RadialShooting.EntireRadialSolution.normalized_ratio_unique
#print axioms RadialShooting.EntireRadialSolution.prescribed_ratio_masses
#print axioms RadialShooting.EntireRadialSolution.prescribed_mass_unique_dilation
