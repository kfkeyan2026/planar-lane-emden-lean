import DiskAllPathMassActualGreen

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.DiskAllPath

/-- Complete all-path disk source-mass and Green proposition. The Green
function is the literal log(1/|x|)/(2*pi). The error contains the actual
within derivative of each entire remainder, including the circular boundary.
No convergence of q/p, exponent ordering, or all-index threshold is assumed. -/
theorem original_disk_all_path_masses :
    (∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀S : ∀n,Solution unitDisk (p n) (q n),
      (Tendsto (fun n=>(2*p n*q n/(p n+q n))*(∫x in unitDisk.region,(S n).v x^(p n))-
        8*Real.pi*Real.exp (1/(1+q n/p n))) atTop (𝓝 0) ∧
      Tendsto (fun n=>(2*p n*q n/(p n+q n))*(∫x in unitDisk.region,(S n).u x^(q n))-
        8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))) atTop (𝓝 0)) ∧
      (∀ᶠn in atTop,ContDiffOn ℝ 1 (S n).u (closure unitDisk.region) ∧
        ContDiffOn ℝ 1 (S n).v (closure unitDisk.region)) ∧
      (∀ρ : ℝ,0<ρ → ρ<1 → ∀ε>0,∀ᶠn in atTop,
        ∀x : Plane,ρ≤‖x‖ → ‖x‖≤1 →
        diskGreenC1Error (2*p n*q n/(p n+q n))
          (8*Real.pi*Real.exp (1/(1+q n/p n)))
          (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))) (S n).u (S n).v x < ε) ∧
      (∀ψ : Plane→ℝ,ContinuousOn ψ (closure unitDisk.region) →
        Tendsto (fun n=>(2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).v x^(p n))-
          (8*Real.pi*Real.exp (1/(1+q n/p n)))*ψ 0) atTop (𝓝 0) ∧
        Tendsto (fun n=>(2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).u x^(q n))-
          (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n)))*ψ 0) atTop (𝓝 0))) ∧
    (∀κ : ℕ→ℝ,Tendsto κ atTop (𝓝 0) →
      Tendsto (fun n=>Real.exp (1/(1+κ n))) atTop (𝓝 (Real.exp 1)) ∧
      Tendsto (fun n=>Real.exp (κ n/(1+κ n))) atTop (𝓝 1)) ∧
    (∀κ : ℕ→ℝ,Tendsto κ atTop atTop →
      Tendsto (fun n=>Real.exp (1/(1+κ n))) atTop (𝓝 1) ∧
      Tendsto (fun n=>Real.exp (κ n/(1+κ n))) atTop (𝓝 (Real.exp 1))) := by
  refine ⟨?_,fun _ h=>EndpointExhaustion.reference_amplitudes_ratio_zero h,
    fun _ h=>EndpointExhaustion.reference_amplitudes_ratio_atTop h⟩
  intro p q hp hq S
  refine ⟨actual_disk_source_mass_errors p q hp hq S,
    (actual_disk_varying_green p q hp hq S).1,?_,actual_disk_source_tests p q hp hq S⟩
  intro ρ hρ _
  exact actual_disk_closed_annulus_green p q hp hq S hρ

end PlanarPDE.DiskAllPath
