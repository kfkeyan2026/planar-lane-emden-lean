import PaperLeastBranchSelection
import PaperLeastEnergyRobinExtraction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology ENNReal
namespace PlanarArxiv.GroundStateBranches
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open Concentration BranchSeparation Multicore Perron
local notation "Plane" => PlanarPDE.Plane

/-- The common one-point energy measure given by least-energy extraction,
expressed in the same atomic data as the multicore identification. -/
def singlePeakEnergyAtoms {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {a:closure D.region} (ha:(a:Plane)∈D.region) (h:SinglePeakConclusion D hg p q hp hq Z atomMass a) :
    EnergyAtoms D p q hp hq Z where
  points:={a}
  inside:=fun b hb=>by simpa only [Finset.mem_singleton.mp hb] using ha
  weightV:=fun _=>atomMass
  weightU:=fun _=>atomMass
  positiveV:=fun _ _=>atomMass_pos
  positiveU:=fun _ _=>atomMass_pos
  measureV:=Real.toNNReal atomMass • (diracProba a).toFiniteMeasure
  measureU:=Real.toNNReal atomMass • (diracProba a).toFiniteMeasure
  atomicV:=by simp only [Finset.sum_singleton];rfl
  atomicU:=by simp only [Finset.sum_singleton];rfl
  limitV:=h.energyV
  limitU:=h.energyU

/-- A failure of uniform finite-branch selection yields one actual
least-energy sequence concentrated at a fixed global Robin minimum. -/
theorem uniform_coverage_of_minimum_identification (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    {k₀ k₁ P:ℝ} (hk₀:0<k₀)
    (W:(a:robinMinima D hg)→(p:ℝ)→P≤p→(κ:Icc k₀ k₁)→Solution D p ((κ:ℝ)*p))
    (hid:∀(p:ℕ→ℝ) (hp:∀n,P≤p n),Tendsto p atTop atTop→∀κ:ℕ→Icc k₀ k₁,
      ∀(hp₁:∀n,0<p n) (hq₁:∀n,0<(κ n:ℝ)*p n) (Z:∀n,Solution D (p n) ((κ n:ℝ)*p n))
      (a:robinMinima D hg) (A:EnergyAtoms D p (fun n=>(κ n:ℝ)*p n) hp₁ hq₁ Z),
      A.points.image Subtype.val={a.val}→∀ᶠn in atTop,sameFields (Z n) (W a (p n) (hp n) (κ n))) :
    ∃Q:ℝ,P≤Q ∧ ∀p hp,Q≤p→∀ (κ:Icc k₀ k₁) (Z:Solution D p ((κ:ℝ)*p)),
      IsLeastEnergy Z→∃a,sameFields Z (W a p hp κ) := by
  classical
  by_contra! hbad
  have hsel (n:ℕ):=hbad (max P ((n:ℝ)+1)) (le_max_left _ _)
  choose p hp hpn κ Z hleast hne using hsel
  have hpt:Tendsto p atTop atTop:=tendsto_atTop_mono
    (fun n=>(show (n:ℝ)≤(n:ℝ)+1 by linarith).trans ((le_max_right _ _).trans (hpn n))) tendsto_natCast_atTop_atTop
  have hpos (n:ℕ):0<p n:=(show 0<(n:ℝ)+1 by positivity).trans_le ((le_max_right _ _).trans (hpn n))
  let q:=fun n=>(κ n:ℝ)*p n
  have hqt:Tendsto q atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ n).property.1 (hpos n).le) (hpt.const_mul_atTop hk₀)
  obtain ⟨j,hj,hp₂,hq₂,a,ha,hS,hmin⟩:=least_energy_robin_minimum_subsequence D hg hconn p q hpt hqt
    Z hleast id strictMono_id
  let a₀:robinMinima D hg:=⟨a,ha,hmin⟩
  let A:=singlePeakEnergyAtoms ha hS
  have hpts:A.points.image Subtype.val={a₀.val}:=by simp [A,a₀,singlePeakEnergyAtoms]
  have hh:=hid (p∘j) (fun n=>hp (j n)) (hpt.comp hj.tendsto_atTop) (κ∘j) _ _ (fun n=>Z (j n)) a₀ A hpts
  obtain ⟨n,hn⟩:=hh.exists
  exact hne (j n) a₀ hn

end PlanarArxiv.GroundStateBranches
