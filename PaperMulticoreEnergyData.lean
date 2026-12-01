import PaperMulticorePeakBounds
import PaperSourceExtraction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Only the given atomic energy concentration in Lemma 5.15. In
particular neither quantization nor a lower bound of 8πe is stored. -/
structure EnergyAtoms (D : Domain) (p q : ℕ→ℝ)
    (hp : ∀n,0<p n) (hq : ∀n,0<q n) (Z : ∀n,Solution D (p n) (q n)) where
  points : Finset (closure D.region)
  inside : ∀a∈points,(a : Plane)∈D.region
  weightV : closure D.region→ℝ
  weightU : closure D.region→ℝ
  positiveV : ∀a∈points,0<weightV a
  positiveU : ∀a∈points,0<weightU a
  measureV : FiniteMeasure (closure D.region)
  measureU : FiniteMeasure (closure D.region)
  atomicV : (measureV : Measure (closure D.region))=
    ∑a∈points,ENNReal.ofReal (weightV a) • Measure.dirac a
  atomicU : (measureU : Measure (closure D.region))=
    ∑a∈points,ENNReal.ofReal (weightU a) • Measure.dirac a
  limitV : Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
    domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
    atTop (𝓝 measureV)
  limitU : Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
    domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
    atTop (𝓝 measureU)

theorem EnergyAtoms.off_atoms_compact_bound {D : Domain} {p q : ℕ→ℝ}
    {hp : ∀n,0<p n} {hq : ∀n,0<q n} {Z : ∀n,Solution D (p n) (q n)}
    (A : EnergyAtoms D p q hp hq Z)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    {k₀ : ℝ} (hk₀ : 0<k₀) (hratio : ∀n,k₀≤q n/p n)
    {S : Set Plane} (hS : IsCompact S) (hSD : S⊆closure D.region)
    (hdis : ∀a∈A.points,(a : Plane)∉S) :
    ∃C>0,∀ᶠn in atTop,∀x∈S,|(Z n).u x|+|(Z n).v x|≤C/p n := by
  apply energy_nonatom_compact_value_bound D p q hp hq hpt hqt Z hk₀ hratio
    A.limitV A.limitU hS hSD
  intro x hx hxc
  have hn : (⟨x,hxc⟩ : closure D.region)∉A.points := fun hh=>hdis _ hh hx
  rw [A.atomicV,A.atomicU]
  exact ⟨finite_dirac_sum_singleton_zero _ _ hn,finite_dirac_sum_singleton_zero _ _ hn⟩

theorem EnergyAtoms.off_atoms_compact_vanish {D : Domain} {p q : ℕ→ℝ}
    {hp : ∀n,0<p n} {hq : ∀n,0<q n} {Z : ∀n,Solution D (p n) (q n)}
    (A : EnergyAtoms D p q hp hq Z)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    {k₀ : ℝ} (hk₀ : 0<k₀) (hratio : ∀n,k₀≤q n/p n)
    {S : Set Plane} (hS : IsCompact S) (hSD : S⊆closure D.region)
    (hdis : ∀a∈A.points,(a : Plane)∉S) :
    ∀ε>0,∀ᶠn in atTop,∀x∈S,|(Z n).u x|+|(Z n).v x|<ε := by
  obtain ⟨C,hC,hb⟩ := A.off_atoms_compact_bound hpt hqt hk₀ hratio hS hSD hdis
  intro ε hε
  filter_upwards [hb,hpt.eventually_gt_atTop (C/ε)] with n hn hm x hx
  have he : C/p n<ε := (div_lt_iff₀ (hp n)).mpr (by
    have hh := (div_lt_iff₀ hε).mp hm
    nlinarith)
  exact (hn x hx).trans_lt he

end PlanarArxiv.Multicore
