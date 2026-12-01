import PaperRobinGapQuotientLimit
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
open RadialPower.Matching RadialPower.ReducedEquations PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

theorem interaction_tendsto {k:ℕ} (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {ξ:ℕ→Fin k→E} {a:Fin k→E} (ha:a∈admissibleConfigurations k D.region)
    (hξ:∀i,Tendsto (fun n=>ξ n i) atTop (𝓝 (a i))):
    Tendsto (fun n=>actualInteractionEnergy D hg (ξ n)) atTop (𝓝 (actualInteractionEnergy D hg a)):=by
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
  unfold actualInteractionEnergy interactionEnergy configurationPhi
  exact tendsto_finsetSum _ (fun i _=>(hR i).sub
    (tendsto_finsetSum _ (fun j hj=>hG i j (Finset.mem_erase.mp hj).1.symm)))

/-- The sharp limit with the actual moving configuration and an actual
limiting ground-state center; no nondegeneracy assumption is used. -/
theorem sharp_gap_of_moving_quotient {k:ℕ} (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ} (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {ξ:ℕ→Fin k→E} {a:Fin k→E} (ha:a∈admissibleConfigurations k D.region)
    (hξ:∀i,Tendsto (fun n=>ξ n i) atTop (𝓝 (a i)))
    {ζ:ℕ→E} {z:E} (hz:z∈D.region) (hζ:Tendsto ζ atTop (𝓝 z))
    (hmin:IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg z))
    (herr:∃C:ℝ,0 ≤ C ∧ ∀ᶠn in atTop,
      |solutionEnergy (Z n)/minimumEnergy D (p n) (q n)-(k:ℝ)-
        4*Real.pi*quotientSlope (p n) (q n)*(actualInteractionEnergy D hg (ξ n)-(k:ℝ)*Perron.robinValue D hg (ζ n))|
        ≤ C/(p n)^2):
    Tendsto (fun n=>(P (p n) (q n))^2*(solutionEnergy (Z n)-(k:ℝ)*minimumEnergy D (p n) (q n))) atTop
      (𝓝 (64*Real.pi^2*Real.exp 1*(actualInteractionEnergy D hg a-(k:ℝ)*sInf (Perron.robinValue D hg '' D.region)))):=by
  have hR:=(((Perron.robinValue_C2 D hg) z hz).contDiffAt (D.isOpen.mem_nhds hz)).continuousAt.tendsto.comp hζ
  have hm:=hmin.csInf_eq
  rw [hm]
  exact sharp_gap_of_quotient hp hq (minimumEnergy_scaled_tendsto D hg hconn p q hp hq)
    ((interaction_tendsto D hg ha hξ).sub (hR.const_mul (k:ℝ))) herr

end PlanarArxiv.RobinGap
