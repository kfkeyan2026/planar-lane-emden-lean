import KnownEntireDirectionalSymmetry
import KnownEntireSlopes
import KnownEntireKernelTransport
import KnownEntireMassClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology
namespace PlanarPDE.KnownEntire

/-- Complete original finite-mass classification and bounded-kernel theorem.
All fields are actual classical plane functions. Radial symmetry, their
common center, normalization, mass constraints and kernel transport are
derived from the original finite-mass equations. -/
theorem original_known_entire :
    (∀u v:Plane→ℝ,ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      (∀x,-Laplacian.laplacian u x=Real.exp (v x)) →
      (∀x,-Laplacian.laplacian v x=Real.exp (u x)) →
      Integrable (fun x=>Real.exp (u x)) → Integrable (fun x=>Real.exp (v x)) →
      ∃c:Plane,
        (∀x y:Plane,‖x-c‖=‖y-c‖ → u x=u y ∧ v x=v y) ∧
        (∀e:Plane,‖e‖=1 → ∀r s:ℝ,0≤r → r<s →
          u (c+s • e)<u (c+r • e) ∧ v (c+s • e)<v (c+r • e)) ∧
        (let a:=(∫x,Real.exp (v x))/(2*Real.pi)
         let b:=(∫x,Real.exp (u x))/(2*Real.pi)
         2<a ∧ 2<b ∧ a*b=2*(a+b) ∧
           ∀e:Plane,‖e‖=1 →
             IntegrableOn (fun r:ℝ=>r*Real.exp (v (c+r • e))) (Ioi 0) ∧
             IntegrableOn (fun r:ℝ=>r*Real.exp (u (c+r • e))) (Ioi 0) ∧
             (∫r in Ioi 0,r*Real.exp (v (c+r • e)))=a ∧
             (∫r in Ioi 0,r*Real.exp (u (c+r • e)))=b)) ∧
    (∀a b:ℝ,2<a → 2<b → a*b=2*(a+b) →
      ∃u v:Plane→ℝ,ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
        (∀x,-Laplacian.laplacian u x=Real.exp (v x)) ∧
        (∀x,-Laplacian.laplacian v x=Real.exp (u x)) ∧
        Integrable (fun x=>Real.exp (u x)) ∧ Integrable (fun x=>Real.exp (v x)) ∧
        (∫x,Real.exp (v x))/(2*Real.pi)=a ∧ (∫x,Real.exp (u x))/(2*Real.pi)=b) ∧
    (∀u₁ v₁ u₂ v₂:Plane→ℝ,
      ContDiff ℝ 2 u₁ → ContDiff ℝ 2 v₁ →
      (∀x,-Laplacian.laplacian u₁ x=Real.exp (v₁ x)) →
      (∀x,-Laplacian.laplacian v₁ x=Real.exp (u₁ x)) →
      Integrable (fun x=>Real.exp (u₁ x)) → Integrable (fun x=>Real.exp (v₁ x)) →
      ContDiff ℝ 2 u₂ → ContDiff ℝ 2 v₂ →
      (∀x,-Laplacian.laplacian u₂ x=Real.exp (v₂ x)) →
      (∀x,-Laplacian.laplacian v₂ x=Real.exp (u₂ x)) →
      Integrable (fun x=>Real.exp (u₂ x)) → Integrable (fun x=>Real.exp (v₂ x)) →
      (∫x,Real.exp (v₁ x))=(∫x,Real.exp (v₂ x)) →
      (∫x,Real.exp (u₁ x))=(∫x,Real.exp (u₂ x)) →
      ∃t:ℝ,0<t ∧ ∃y₀:Plane,∀x:Plane,
        u₂ x=u₁ (t • (x-y₀))+2*Real.log t ∧ v₂ x=v₁ (t • (x-y₀))+2*Real.log t) ∧
    (∀u v f g:Plane→ℝ,ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      (∀x,-Laplacian.laplacian u x=Real.exp (v x)) →
      (∀x,-Laplacian.laplacian v x=Real.exp (u x)) →
      Integrable (fun x=>Real.exp (u x)) → Integrable (fun x=>Real.exp (v x)) →
      ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      (∀x,-Laplacian.laplacian f x=Real.exp (v x)*g x) →
      (∀x,-Laplacian.laplacian g x=Real.exp (u x)*f x) →
      (∃M:ℝ,∀x,|f x|≤M ∧ |g x|≤M) →
      ∃a:ℝ,∃w:Plane,∀x:Plane,
        f x=a*(2+fderiv ℝ u x x)+fderiv ℝ u x w ∧
        g x=a*(2+fderiv ℝ v x x)+fderiv ℝ v x w) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v hu hv hpu hpv hiu hiv
    obtain ⟨c,hrad,hstrict⟩ := actual_finite_mass_entire_pair_common_center hu hv hpu hpv hiu hiv
    obtain ⟨ha,hb,hab⟩ := actual_centered_mass_conditions hu hv hpu hpv hiu hiv c hrad
    exact ⟨c,hrad,hstrict,ha,hb,hab,fun _ he => actual_centered_ray_masses hu hv hpu hpv hiu hiv c hrad he⟩
  · intro a b ha hb hab
    obtain ⟨S,hS,hA,hB⟩ := actual_prescribed_mass_realization ha hb hab
    refine ⟨S.u,S.v,S.smooth_u,S.smooth_v,S.equation_u,S.equation_v,hS.1,hS.2,?_,?_⟩
    · simpa only [PlanarEntireSolution.massA,one_div,div_eq_mul_inv,one_mul,mul_comm] using hA
    · simpa only [PlanarEntireSolution.massB,one_div,div_eq_mul_inv,one_mul,mul_comm] using hB
  · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hpu₁ hpv₁ hiu₁ hiv₁ hu₂ hv₂ hpu₂ hpv₂ hiu₂ hiv₂ hA hB
    obtain ⟨c₁,hrad₁,_⟩ := actual_finite_mass_entire_pair_common_center hu₁ hv₁ hpu₁ hpv₁ hiu₁ hiv₁
    obtain ⟨c₂,hrad₂,_⟩ := actual_finite_mass_entire_pair_common_center hu₂ hv₂ hpu₂ hpv₂ hiu₂ hiv₂
    exact actual_centered_prescribed_mass_unique hu₁ hv₁ hpu₁ hpv₁ hiu₁ hiv₁
      hu₂ hv₂ hpu₂ hpv₂ hiu₂ hiv₂ c₁ c₂ hrad₁ hrad₂ hA hB
  · intro u v f g hu hv hpu hpv hiu hiv hf hg hpf hpg hb
    obtain ⟨c,hrad,_⟩ := actual_finite_mass_entire_pair_common_center hu hv hpu hpv hiu hiv
    exact actual_centered_kernel_classification hu hv hpu hpv hiu hiv c hrad hf hg hpf hpg hb

end PlanarPDE.KnownEntire
