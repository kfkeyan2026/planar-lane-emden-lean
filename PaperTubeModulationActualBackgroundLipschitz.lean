import TubeModulationGramEquiv
import PaperTubeModulationScaledBackgroundBCF
import TubeModulationScaledConfiguration
import PaperTubeModulationBackgroundSupply

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open LinearInverse ProjectionCell Geometric Matching
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The given actual approximate family is uniformly Lipschitz in the
physical modulation coordinates. The actual spatial gradient, ordinary
derivative data, scale ratio and all coordinate bounds are filled inside.
The scaled neighbourhood may be any convex set mapped into interior K. -/
theorem actual_background_family_scaled_lipschitz {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ ρ H Cg Cr m l u σ η Cd:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ ζ:ℝ→ℝ} (hζ:∀r≥0,|ζ r|≤1) (hCd:0≤Cd) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→
      ∀d:K→ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
      (∀ξ,(d ξ).p=p)→(∀ξ,(d ξ).κ=κ)→
      ∀A:BackgroundFamilySupply d χ ζ σ η Cd,∀ξ₀:K,
      let δ:=fun i=>Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))
      ∀S:Set (Fin N×Fin 2→ℝ),Convex ℝ S→
      (∀t∈S,physicalCenterMap p δ ξ₀ t∈interior K)→
      ContDiffOn ℝ 1 (A.B ∘ physicalCenterMap p δ ξ₀) S ∧
      (∀t∈S,‖fderiv ℝ (A.B ∘ physicalCenterMap p δ ξ₀) t‖≤C) ∧
      ∀s∈S,∀t∈S,
        ‖A.B (physicalCenterMap p δ ξ₀ t)-A.B (physicalCenterMap p δ ξ₀ s)‖≤C*‖t-s‖ := by
  obtain ⟨P,C₀,hP,hC₀,hbound⟩:=actual_background_scaled_coordinate_BCF
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hζ hCd
    (R:=Real.exp (2*H)) (Real.exp_pos _).le
  refine ⟨P,(2*(N:ℝ))*C₀+1,hP,by positivity,?_⟩
  intro p κ hp d hdp hdk A ξ₀ δ S hS hmap
  have hBC1 (t) (ht:t∈S):ContDiffAt ℝ 1 A.B (physicalCenterMap p δ ξ₀ t):=
    (A.hB _ (hmap t ht)).contDiffAt (isOpen_interior.mem_nhds (hmap t ht))
  have hc (t) (ht:t∈S) (i:Fin N) (k:Fin 2):
      ‖(p*δ i) • fderiv ℝ A.B (physicalCenterMap p δ ξ₀ t)
        (configurationCoordinateDirection i k)‖≤C₀:=by
    let β:K:=⟨physicalCenterMap p δ ξ₀ t,interior_subset (hmap t ht)⟩
    let D:=A.D β (hmap t ht) (i,k)
    have hd:=A.hD β (hmap t ht) (i,k)
    have hr:δ i/Real.exp (-((d β).p*concentrationRate (d β).κ+((d β).z i).1))≤Real.exp (2*H):=by
      rw [hdp,hdk]
      change Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))/
        Real.exp (-(p*concentrationRate κ+((d β).z i).1))≤Real.exp (2*H)
      rw [←Real.exp_sub]
      apply Real.exp_le_exp.mpr
      linarith [(abs_le.mp ((d ξ₀).hz i).1).1,(abs_le.mp ((d β).hz i).1).2]
    have hh:=hbound (d β) (by simpa only [hdp] using hp) i k D σ η (δ i)
      (Real.exp_pos _).le hr hd.2.2.2.2.2
    rw [hdp,hd.2.2.2.1,hd.2.2.2.2.1] at hh
    exact hh
  obtain ⟨hC1,hLip⟩:=scaled_background_lipschitz p δ ξ₀ A.B hS hBC1 hC₀.le hc
  refine ⟨hC1,?_,?_⟩
  · intro t ht
    exact (scaled_configuration_fderiv_bound p δ ξ₀ A.B t
      ((hBC1 t ht).differentiableAt (by norm_num)) hC₀.le (hc t ht)).2.trans (by linarith)
  · intro s hs t ht
    exact (hLip s hs t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end PlanarArxiv.Construction
