import PaperRobinGapAtomicTests
import PaperAnnulusPolygonEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE MeasureTheory
open scoped Topology NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.ReducedEquations PlanarArxiv.Multicore PlanarArxiv.RobinGap
local notation "E" => PlanarPDE.Plane
variable {k:ℕ} [NeZero k] {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

def polygonEmbedding {s:ℝ} (hr:0<r) (hs:s∈Ioo r b):Fin k↪closure (annulus r b) where
  toFun i:=⟨polygon s i,subset_closure (polygon_mem hr hs i)⟩
  inj' _ _ he:=polygon_injective (hr.trans hs.1) (congrArg Subtype.val he)

theorem PolygonBranch.energy_atoms (S:PolygonBranch k hr hrb hg k₀ k₁) (W:S.family.ProfileFamily S.threshold)
    (hk₀:0<k₀) (hk:k₀ ≤ k₁) {p:ℕ→ℝ} (hp:∀n,W.start ≤ p n) (hpt:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {κstar s:ℝ} (hκ:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 κstar)) (hκp:0<κstar)
    (hs:Tendsto (fun n=>(S.radius (p n) ((le_max_right _ _).trans (W.large.trans (hp n))) (κ n):ℝ))
      atTop (𝓝 s)) (hst:s∈Icc S.u S.v):
    let D:=annulusDomain r b hr hrb
    let Z:=fun n=>S.solution (p n) ((le_max_right _ _).trans (W.large.trans (hp n))) (κ n)
    let q:=fun n=>(κ n:ℝ)*p n
    let a:Fin k↪closure D.region:=polygonEmbedding hr ⟨S.radii.1.trans_le hst.1,hst.2.trans_lt S.radii.2.2⟩
    ∃(hp₀:∀n,0<p n) (hq₀:∀n,0<q n),∃A:EnergyAtoms D p q hp₀ hq₀ Z,
      A.points=Finset.univ.map a ∧ ∀z∈A.points,A.weightU z=atomMass ∧ A.weightV z=atomMass:=by
  intro D Z q a
  have hp₀ n:0<p n:=S.family.constants.2.2.2.1.trans_le ((le_max_left _ _).trans (W.large.trans (hp n)))
  have hq₀ n:0<q n:=mul_pos (hk₀.trans_le (κ n).property.1) (hp₀ n)
  refine ⟨hp₀,hq₀,energy_atoms_at_centers hp₀ hq₀ Z a (polygon_mem hr
    ⟨S.radii.1.trans_le hst.1,hst.2.trans_lt S.radii.2.2⟩) ?_⟩
  have hratio:Tendsto (fun n=>endpointExponentRatio (κ n:ℝ)) atTop (𝓝 (endpointExponentRatio κstar)):=by
    unfold endpointExponentRatio
    exact (tendsto_const_nhds.mul hκ).div (tendsto_const_nhds.add hκ) (by positivity)
  have heq n:P (p n) (q n)=endpointExponentRatio (κ n:ℝ)*p n:=
    (endpointExponent_eq (hp₀ n) (hk₀.trans_le (κ n).property.1)).symm
  intro φ
  have hh:=S.path_energy W hk₀ hk hp hpt κ hκ hκp hs φ
  have hmass:endpointExponentRatio κstar*(2*Real.pi*Real.exp 1*radialB κstar*(∑i:Fin k,φ (polygon s i)))=
      atomMass*∑i:Fin k,φ (a i):=by
    change _=atomMass*∑i:Fin k,φ (polygon s i)
    unfold atomMass
    rw [show endpointExponentRatio κstar*(2*Real.pi*Real.exp 1*radialB κstar*(∑i:Fin k,φ (polygon s i)))=
      2*Real.pi*Real.exp 1*(endpointExponentRatio κstar*radialB κstar)*(∑i:Fin k,φ (polygon s i)) from by ring,
      endpointExponentRatio_radialB hκp]
    ring
  have hv:=hratio.mul hh.1
  have hu:=hratio.mul hh.2
  rw [hmass] at hv hu
  constructor
  · simpa only [heq,mul_assoc,Z,D,annulusDomain] using hv
  · simpa only [heq,mul_assoc,Z,D,annulusDomain,q] using hu

end PlanarArxiv.AnnularGreen
