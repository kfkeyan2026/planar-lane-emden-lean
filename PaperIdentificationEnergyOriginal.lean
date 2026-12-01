import PaperIdentificationQuantizedEnergyCorrection
import PaperIdentificationParameterMargins
import PaperFiniteCoresData
import ConstructionParameterSelection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual RadialPower
theorem QuantizedFiniteCores.log_energy_correction_original {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁ κ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    : ∃C>0,∀ᶠn in atTop,|P (p n) (q n)*solutionEnergy (Z n)/(atomMass*(Q.atoms.points.card:ℝ))-
      (1-2*Real.log (P (p n) (q n))/P (p n) (q n))|≤C/P (p n) (q n):=by
  classical
  have hk:k₀≤k₁:=(hratio 0).1.trans (hratio 0).2
  obtain ⟨m,l,u,_,_,hJ,hm,_⟩:=construction_parameter_selection hk₀ hk
  obtain ⟨m₀,γ,hmm,hγ,hγ1,hmγ,hmass⟩:=identification_parameter_margins hJ hk₀ hm
  obtain ⟨ρ,hρ,ξ,hball,hsep,hmax,_⟩:=Q.core_description_exists
  exact Q.log_energy_correction hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1 hmγ hmm hmass
    hρ hball hsep ξ hmax Q.atoms.points.equivFin.symm (r:=ρ/8) (by positivity) (by linarith)

end PlanarArxiv.Multicore