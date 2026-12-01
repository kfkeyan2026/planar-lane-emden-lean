import RobinMinimumOriginalStatement
import OwnMassGreenOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.GeneralEnergyMain
open CommonConcentration AllPathSourceRobin OwnMassGreen NormalizedBoundary LeastEnergy.Actual
open RadialPower.MatchingGreen RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- One subsequence and one point carry all literal energy, source,
Robin and closed-domain C1 conclusions simultaneously. -/
def PathConclusions (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (Z : ∀n,Solution D (p n) (q n)) (K : Set Plane) : Prop :=
  ∃j : ℕ→ℕ,StrictMono j ∧ ∃hp : ∀n,2≤p (j n),∃hq : ∀n,2≤q (j n),
    ∃a : closure D.region,(a:Plane)∈K ∧
      CommonEnergyConcentrates (fun n=>Z (j n)) hp hq a ∧
      SourceRobinUnshiftedLimits D hg (p∘j) (q∘j) (fun n=>Z (j n)) a ∧
      OwnMassGreenCompactConvergence D hg (p∘j) (q∘j) (fun n=>Z (j n)) a ∧
      ((∀n,LeastEnergy.IsLeastEnergy (Z (j n))) →
        IsLeast ((canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg) '' D.region)
          (canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg a))

theorem path_conclusions_from_common_concentration (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (K : Set Plane) (hK : K⊆D.region)
    (hsub : HasCommonConcentrationSubsequence Z K id) : PathConclusions D hg p q Z K := by
  obtain ⟨j,hj,_hij,hp,hq,a,ha,hconc⟩ := hsub
  change ∀n,2≤p (j n) at hp
  change ∀n,2≤q (j n) at hq
  have hgerm : EnergyConcentrationGerm D (p∘j) (q∘j) (fun n=>Z (j n)) a := by
    refine ⟨0,(fun n=>by simpa using (show 0<p (j n)+1 by linarith [hp n])),
      (fun n=>by simpa using (show 0<q (j n)+1 by linarith [hq n])),?_,?_⟩
    · simpa only [Function.comp_def,Nat.add_zero,id_eq] using hconc.1
    · simpa only [Function.comp_def,Nat.add_zero,id_eq] using hconc.2.1
  have hptj := hpt.comp hj.tendsto_atTop
  have hqtj := hqt.comp hj.tendsto_atTop
  have hEtj := hEt.comp hj.tendsto_atTop
  have hsource := source_robin_conclusions_of_energy_concentration_germ D hg
    (p∘j) (q∘j) hptj hqtj (fun n=>Z (j n)) hEtj a hgerm (hK ha)
  refine ⟨j,hj,hp,hq,a,ha,hconc,hsource.2,
    original_all_path_own_mass_green D hg (p∘j) (q∘j) hptj hqtj
      (fun n=>Z (j n)) hEtj a hgerm (hK ha),?_⟩
  intro hleast
  exact (RobinMinimum.original_least_energy_robin_minimum D hg hconn
    (p∘j) (q∘j) hptj hqtj (fun n=>Z (j n)) hleast a hgerm).2

/-- Complete main theorem on a general connected domain: uniform sharp
energy rate, existence and lower bound, and simultaneous concentration,
Robin selection and actual own-mass C1 convergence for arbitrary paths. -/
theorem original_general_energy_main (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃C : ℝ,∃K : Set Plane,0<C ∧ IsCompact K ∧ K⊆D.region ∧
      (∀p q : ℝ,2≤p → 2≤q → ∃Z : Solution D p q,LeastEnergy.IsLeastEnergy Z) ∧
      (∀p q : ℝ,2≤p → 2≤q → ∀Z : Solution D p q,
        solutionEnergy Z=(∫x in D.region,(Z.u x)^(q+1)) ∧
        solutionEnergy Z=(∫x in D.region,(Z.v x)^(p+1)) ∧
        8*Real.pi*Real.exp 1-C*Real.log (min p q)/(min p q)≤
          (2*p*q/(p+q))*solutionEnergy Z) ∧
      (∀p q : ℝ,2≤p → 2≤q → ∀Z : Solution D p q,LeastEnergy.IsLeastEnergy Z →
        |(2*p*q/(p+q))*solutionEnergy Z-8*Real.pi*Real.exp 1|≤
          C*Real.log (min p q)/(min p q)) ∧
      (∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z : ∀n,Solution D (p n) (q n),
        Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
          atTop (𝓝 (8*Real.pi*Real.exp 1)) → PathConclusions D hg p q Z K) ∧
      (∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z : ∀n,Solution D (p n) (q n),(∀n,LeastEnergy.IsLeastEnergy (Z n)) →
          PathConclusions D hg p q Z K) := by
  obtain ⟨C,hC,hex,hall,hmin,_hliminf,_hlim⟩ :=
    LeastEnergy.original_least_energy_all_exponents D hg hconn
  obtain ⟨K,hK,hKΩ,hsub,_hleastsub⟩ := original_common_concentration_all_paths D hg hconn
  have hpaths : ∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀Z : ∀n,Solution D (p n) (q n),
      Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
        atTop (𝓝 (8*Real.pi*Real.exp 1)) → PathConclusions D hg p q Z K := by
    intro p q hpt hqt Z hEt
    exact path_conclusions_from_common_concentration D hg hconn p q hpt hqt Z hEt K hKΩ
      (hsub p q hpt hqt Z hEt id strictMono_id)
  refine ⟨C,K,hC,hK,hKΩ,?_,hall,?_,hpaths,?_⟩
  · intro p q hp hq
    obtain ⟨Z,hZ,_he⟩ := hex p q hp hq
    exact ⟨Z,hZ⟩
  · intro p q hp hq Z hZ
    exact (hmin p q hp hq Z hZ).2
  · intro p q hpt hqt Z hZ
    exact hpaths p q hpt hqt Z
      (least_energy_limit_without_prefix_restriction D hg hconn p q hpt hqt Z hZ)

end PlanarPDE.GeneralEnergyMain
