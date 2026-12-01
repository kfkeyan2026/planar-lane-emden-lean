import PaperAnnulusPolygonBranch
import PaperAnnulusFamilyProfiles
import PaperMinimumEnergy
import EndpointExhaustionNormalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE MeasureTheory
open scoped Topology NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.ReducedEquations PlanarPDE.LeastEnergy.Actual
local notation "E" => PlanarPDE.Plane

variable {k:ℕ} [NeZero k] {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

def PolygonBranch.center (S:PolygonBranch k hr hrb hg k₀ k₁)
    {p:ℝ} (hp:S.threshold ≤ p) (κ:Icc k₀ k₁):S.family.neighborhood:=
  ⟨polygon (S.radius p hp κ),interior_subset (S.family.inside (mem_image_of_mem _ (S.radius p hp κ).property))⟩

def PolygonBranch.profileCenter (S:PolygonBranch k hr hrb hg k₀ k₁) (W:S.family.ProfileFamily S.threshold)
    (p:ℝ) (hp:W.start ≤ p) (κ:Icc k₀ k₁):S.family.neighborhood:=
  S.center ((le_max_right _ _).trans (W.large.trans hp)) κ

theorem PolygonBranch.profile_fields (S:PolygonBranch k hr hrb hg k₀ k₁) (W:S.family.ProfileFamily S.threshold)
    {p:ℝ} (hp:W.start ≤ p) (κ:Icc k₀ k₁):
    let t:=(κ,S.profileCenter W p hp κ)
    let Z:=S.solution p ((le_max_right _ _).trans (W.large.trans hp)) κ
    (W.B p hp).c t=0 ∧ (W.B p hp).correctedU t=Z.u ∧ (W.B p hp).correctedV t=Z.v:=by
  intro t Z
  have h:=S.fields p ((le_max_right _ _).trans (W.large.trans hp)) κ
  obtain ⟨hc,hu,hv⟩:=W.agrees p hp
  exact ⟨by rw [hc];exact h.1, (funext (hu t)).trans h.2.1.symm, (funext (hv t)).trans h.2.2.symm⟩

/-- For centers converging to any radius in the compact bracket, both
physical nonlinear energy measures concentrate on exactly its vertices. -/
theorem PolygonBranch.path_energy (S:PolygonBranch k hr hrb hg k₀ k₁) (W:S.family.ProfileFamily S.threshold)
    (hk₀:0<k₀) (hk:k₀ ≤ k₁) {p:ℕ→ℝ} (hp:∀n,W.start ≤ p n) (hpt:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {κstar s:ℝ} (hκ:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 κstar)) (hκp:0<κstar)
    (hs:Tendsto (fun n=>(S.radius (p n) ((le_max_right _ _).trans (W.large.trans (hp n))) (κ n):ℝ))
      atTop (𝓝 s)) (φ:E→ᵇℝ):
    let D:=annulusDomain r b hr hrb
    let Z:=fun n=>S.solution (p n) ((le_max_right _ _).trans (W.large.trans (hp n))) (κ n)
    let mass:=2*Real.pi*Real.exp 1*radialB κstar*(∑i:Fin k,φ (polygon s i))
    Tendsto (fun n=>p n*(∫x in D.region,φ x*(Z n).v x^(p n+1))) atTop (𝓝 mass) ∧
    Tendsto (fun n=>p n*(∫x in D.region,φ x*(Z n).u x^((κ n:ℝ)*p n+1))) atTop (𝓝 mass):=by
  intro D Z mass
  let F:=S.family
  obtain ⟨hm,hσ,_⟩:=F.parameters
  obtain ⟨hρ,hH,hCg,_hP,hM,_⟩:=F.constants
  have hh:=annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num)
  have hcenter (i:Fin k):Tendsto (fun n=>(S.profileCenter W (p n) (hp n) (κ n)).val i) atTop (𝓝 (polygon s i)):=
    (hs.smul_const (polygonDirection i))
  have hcz n j:=congrFun (S.profile_fields W (hp n) (κ n)).1 j
  have H:=(W.inner (S.profileCenter W)).path_energy_measures hh (by norm_num) (by norm_num) F.interval
    hk₀ hk (by linarith) hρ hH hCg.le F.parameters.2.2.2.1 hM F.compact F.balls F.separated
    (F.cutoffC2.of_le (by norm_num)) F.cutoffNear hp hpt κ hκ hκp hcenter hcz φ
  have hv n:(W.B (p n) (hp n)).correctedV (κ n,S.profileCenter W (p n) (hp n) (κ n))=(Z n).v:=
    (S.profile_fields W (hp n) (κ n)).2.2
  have hu n:(W.B (p n) (hp n)).correctedU (κ n,S.profileCenter W (p n) (hp n) (κ n))=(Z n).u:=
    (S.profile_fields W (hp n) (κ n)).2.1
  simpa only [D,mass,annulusDomain,hv,hu] using H

end PlanarArxiv.AnnularGreen
