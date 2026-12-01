import PaperIdentificationStateCoordinates
import PaperRadialEnergyLimit
import PaperIdentificationAmplitudeProduct
import PaperRobinGapMovingCenters
import PaperFiniteCoresCritical
import PaperConstructionGreenData
import PaperRobinMinimumAttained

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration PlanarArxiv.Multicore
open RadialPower.ProjectionCell RadialPower.Matching RadialPower.ReducedEquations PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

theorem configuration_phi_tendsto {k:ℕ} (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {ξ:ℕ→Fin k→E} {a:Fin k→E} (ha:a∈admissibleConfigurations k D.region)
    (hξ:∀i,Tendsto (fun n=>ξ n i) atTop (𝓝 (a i))):
    ∀i,Tendsto (fun n=>configurationPhi (Perron.robinValue D hg) (Perron.green D hg) (ξ n) i) atTop (𝓝 (configurationPhi (Perron.robinValue D hg) (Perron.green D hg) a i)):=by
  let hb:=D.compact.isBounded.subset subset_closure
  have hR (i:Fin k):Tendsto (fun n=>Perron.robinValue D hg (ξ n i)) atTop (𝓝 (Perron.robinValue D hg (a i))):=
    (((Perron.robinValue_C2 D hg) _ (ha.1 i)).contDiffAt (D.isOpen.mem_nhds (ha.1 i))).continuousAt.tendsto.comp (hξ i)
  have hG (i j:Fin k) (hij:i≠j):
      Tendsto (fun n=>Perron.green D hg (ξ n i) (ξ n j)) atTop (𝓝 (Perron.green D hg (a i) (a j))):=by
    have hc:=canonicalGreen_contDiffAt D.isOpen hb hg (ha.1 i) (ha.1 j) (ha.2 i j hij)
    have hp:=hc.continuousAt.tendsto.comp ((hξ i).prodMk_nhds (hξ j))
    rw [canonicalGreen_eq_actual D hg (ha.1 j)] at hp
    apply hp.congr'
    filter_upwards [(hξ j).eventually (D.isOpen.mem_nhds (ha.1 j))] with n hn
    exact canonicalGreen_eq_actual D hg hn _
  intro i
  exact (hR i).sub (tendsto_finsetSum _ (fun j hj=>hG i j (Finset.mem_erase.mp hj).1.symm))
/-- A change of the written exponent preserves the radial energy integral. -/
theorem radial_energy_cast_exponent {p q b s:ℝ} (h:q=b) (A:RadialPower.PowerSolution p q s):
    radialEnergy (h ▸ A : RadialPower.PowerSolution p b s)=radialEnergy A:=by
  subst b
  rfl

/-- Physical peak data for one solution path at a specified ordered configuration. -/
structure PhysicalCellData {k:ℕ} (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q E₀:ℕ→ℝ) (a:Fin k→E) (l u:ℝ) where
  L : Fin k→ℕ→ℝ
  s : Fin k→ℕ→ℝ
  rad : ∀i n,RadialPower.PowerSolution (p n) (q n) (s i n)
  centers : ℕ→Fin k→E
  tendsto_centers : ∀i,Tendsto (fun n=>centers n i) atTop (𝓝 (a i))
  shape_mem : ∀i,∀ᶠn in atTop,s i n∈Icc l u
  bounded_scale : ∃B>0,∀ᶠn in atTop,∀i,|L i n-p n*concentrationRate (q n/p n)|≤B
  bounded_shift : ∃B>0,∀ᶠn in atTop,∀i,
    |p n*(s i n-RadialShooting.massRatioParameter RadialShooting.globalSolution (q n/p n))|≤B
  coordinates : ∃C>0,∀ᶠn in atTop,∀i,
    |L i n-p n*concentrationRate (q n/p n)-radialLambda (q n/p n)-2*Real.pi*
      configurationPhi (Perron.robinValue D hg) (Perron.green D hg) (centers n) i|≤C/p n ∧
    |s i n-RadialShooting.massRatioParameter RadialShooting.globalSolution (q n/p n)-radialT (q n/p n)/p n|
        ≤C/(p n)^2
  energy : Tendsto (fun n=>P (p n) (q n)*(p n*E₀ n-
      ∑i,cellAmplitudeProduct (p n) (q n) (L i n)*radialEnergy (rad i n))) atTop (𝓝 0)

end PlanarArxiv.RobinGap