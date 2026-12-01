import ProjectionPoissonAETransfer
import PaperConstructionGreenClassical
import ProjectionPhysicalSourceSmooth
import ProjectionFourthRemainderLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace RadialPower
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.ProjectionWeak RadialPower.ProjectionCell
open scoped Topology ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
namespace PlanarArxiv.Construction
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Any actual C2 representative of the original H01 solution has its
genuine pointwise zero boundary trace and the actual pointwise Poisson equation. -/
theorem classical_poisson_spec_of_regular_representative {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgeometry : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀ x ∈ frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {f P : Plane → ℝ} (hf : ContDiff ℝ 2 f) (hP : IsH01Poisson Ω f P)
    (hreg : ContDiffOn ℝ 2 P (closure Ω)) :
    EqOn P (fun _ => 0) (frontier Ω) ∧
      ∀ x ∈ Ω,-Laplacian.laplacian P x=f x := by
  obtain ⟨v,hv,ha,hz,_⟩ := classical_Dirichlet_solution hΩ hΩb hgeometry hgraph hα hα1 (hf.of_le (by norm_num)) hP
  have he := continuous_weak_representatives_unique_on_closure hΩ
    hreg.continuousOn hv.continuousOn (EventuallyEq.rfl : P =ᵐ[volume.restrict Ω] P) ha
  refine ⟨fun x hx => (he (frontier_subset_closure hx)).trans (hz hx),?_⟩
  intro x hx
  exact (poisson_pointwise_of_C2_representative hΩ hf.continuous.continuousOn hP
    (hreg.mono subset_closure) EventuallyEq.rfl x hx).1

end PlanarArxiv.Construction

namespace PlanarArxiv.Construction
open ProjectionWeak ProjectionSpatial ProjectionTail ProjectionBoundaryRegularity.ClassicalBridge

/-- The exact manuscript formulas on the original C2,alpha domain use the actual Perron Green regular
part and genuine classical harmonic remainders. The displayed projections are
actual H01 variational solutions and classical zero-boundary Poisson solutions.
The uniform smallness estimate is assembled separately. -/
theorem actual_classical_projection_formula {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgeometry : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀ x ∈ frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {p κ s : ℝ} (a : PowerSolution p (κ*p) s) (hp : 2 < p) (hq : 2 < κ*p)
    (ell : ℝ) (ξ : Plane) {d : ℝ} (hd : 0 < d) (hball : Metric.ball ξ d ⊆ Ω) :
    let L := p*concentrationRate κ+ell
    let A := amplitudeU p (κ*p) L
    let B := amplitudeV p (κ*p) L
    let δ := Real.exp (-L)
    let U := fun x : Plane => (A/(κ*p))*((κ*p)+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    let H := greenRegularPart hΩ hΩb hgeometry ξ (hball (Metric.mem_ball_self hd))
    ∃ RU RV : Plane → ℝ,
      ContDiffOn ℝ 2 RU (closure Ω) ∧ ContDiffOn ℝ 2 RV (closure Ω) ∧
      HarmonicOnNhd RU Ω ∧ HarmonicOnNhd RV Ω ∧
      EqOn RU (physicalRemainderU a ell ξ) (frontier Ω) ∧
      EqOn RV (physicalRemainderV a ell ξ) (frontier Ω) ∧
      let PU := fun x => (A/(κ*p))*(a.u (δ⁻¹*‖x-ξ‖)-tailC a+massA a*L-
        2*Real.pi*massA a*H x)-RU x
      let PV := fun x => (B/p)*(a.v (δ⁻¹*‖x-ξ‖)-tailD a+massB a*L-
        2*Real.pi*massB a*H x)-RV x
      IsH01Poisson Ω (fun x => (max (V x) 0)^p) PU ∧
      IsH01Poisson Ω (fun x => (max (U x) 0)^(κ*p)) PV ∧
      ContDiffOn ℝ 2 PU (closure Ω) ∧ ContDiffOn ℝ 2 PV (closure Ω) ∧
      EqOn PU (fun _ => 0) (frontier Ω) ∧ EqOn PV (fun _ => 0) (frontier Ω) ∧
      (∀ x ∈ Ω,-Laplacian.laplacian PU x=(max (V x) 0)^p) ∧
      ∀ x ∈ Ω,-Laplacian.laplacian PV x=(max (U x) 0)^(κ*p) := by
  dsimp only
  let L := p*concentrationRate κ+ell
  let A := amplitudeU p (κ*p) L
  let B := amplitudeV p (κ*p) L
  let H := greenRegularPart hΩ hΩb hgeometry ξ (hball (Metric.mem_ball_self hd))
  obtain ⟨H₀,R₀,S₀,hH₀,hR₀,hS₀,hHt,hRt,hSt,hPU₀,hPV₀⟩ :=
    actual_weak_projection_formula hΩ hΩb a (by linarith) (by linarith) ell ξ hd hball
  obtain ⟨hH,_,_,_,hHa⟩ := greenRegularPart_classical_spec hΩ hΩb hgeometry hgraph hα hα1 ξ
    (hball (Metric.mem_ball_self hd))
  have hHae : H =ᵐ[volume.restrict Ω] H₀ := hHa d hd hball H₀ hH₀ hHt
  obtain ⟨hF,hG,hFb,hGb⟩ := physical_remainders_four_lifting hΩ a hp hq ell ξ hd hball
  obtain ⟨RU,hRU,hRUa,hRUb,hRUH,_⟩ := classical_harmonic_replacement
    hΩ hΩb hgeometry hgraph hα hα1 hF hR₀ hRt
  obtain ⟨RV,hRV,hRVa,hRVb,hRVH,_⟩ := classical_harmonic_replacement
    hΩ hΩb hgeometry hgraph hα hα1 hG hS₀ hSt
  let PU := fun x => (A/(κ*p))*(a.u ((Real.exp (-L))⁻¹*‖x-ξ‖)-tailC a+massA a*L-
    2*Real.pi*massA a*H x)-RU x
  let PV := fun x => (B/p)*(a.v ((Real.exp (-L))⁻¹*‖x-ξ‖)-tailD a+massB a*L-
    2*Real.pi*massB a*H x)-RV x
  have hPU := hPU₀.congr_ae (show _ =ᵐ[volume.restrict Ω] PU from by
    filter_upwards [hHae,hRUa] with x hx hr
    dsimp only [PU]
    rw [← hx,← hr])
  have hPV := hPV₀.congr_ae (show _ =ᵐ[volume.restrict Ω] PV from by
    filter_upwards [hHae,hRVa] with x hx hr
    dsimp only [PV]
    rw [← hx,← hr])
  obtain ⟨hU,hV,_⟩ := actual_defined_physical_cells a (by linarith) (by linarith) L ξ
  have hcU : ContDiffOn ℝ 2 (fun x => (A/(κ*p))*
      ((κ*p)+tailC a-massA a*L+2*Real.pi*massA a*H x)) (closure Ω) :=
    contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul hH))
  have hcV : ContDiffOn ℝ 2 (fun x => (B/p)*
      (p+tailD a-massB a*L+2*Real.pi*massB a*H x)) (closure Ω) :=
    contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul hH))
  have hPUreg : ContDiffOn ℝ 2 PU (closure Ω) := by
    convert! (hU.contDiffOn.sub hcU).sub hRU using 1
    ext x
    dsimp [PU,A,H,L]
    ring
  have hPVreg : ContDiffOn ℝ 2 PV (closure Ω) := by
    convert! (hV.contDiffOn.sub hcV).sub hRV using 1
    ext x
    dsimp [PV,B,H,L]
    ring
  obtain ⟨hf,hg⟩ := actual_defined_physical_sources_C2 a hp hq L ξ
  obtain ⟨hPUz,hPUeq⟩ := classical_poisson_spec_of_regular_representative hΩ hΩb hgeometry hgraph hα hα1 hf hPU hPUreg
  obtain ⟨hPVz,hPVeq⟩ := classical_poisson_spec_of_regular_representative hΩ hΩb hgeometry hgraph hα hα1 hg hPV hPVreg
  exact ⟨RU,RV,hRU,hRV,hRUH,hRVH,hRUb.trans hFb,hRVb.trans hGb,
    hPU,hPV,hPUreg,hPVreg,hPUz,hPVz,hPUeq,hPVeq⟩

end PlanarArxiv.Construction
