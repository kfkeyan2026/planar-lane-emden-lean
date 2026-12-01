import PaperFullGreenValues
import Mathlib.Topology.UrysohnsLemma

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- A cutoff is identically one on a whole neighborhood of every energy atom,
and has support separated from the prescribed closed-domain compact target. -/
theorem finite_atom_cutoff (D : Domain) (F : Finset (closure D.region))
    (hFD : ∀ a ∈ F, (a : Plane) ∈ D.region)
    {S : Set Plane} (hSc : IsCompact S) (hSF : ∀ a ∈ F, (a : Plane) ∉ S) :
    ∃ U : Set Plane, IsOpen U ∧ (∀ a ∈ F, (a : Plane) ∈ U) ∧
      ∃ χ : C(Plane,ℝ), EqOn χ (fun _ => 1) U ∧
        tsupport χ ⊆ D.region ∧ Disjoint S (tsupport χ) ∧
        ∀ x, χ x ∈ Icc (0:ℝ) 1 := by
  let B : Set Plane := Subtype.val '' (F : Set (closure D.region))
  have hB : IsCompact B := F.finite_toSet.isCompact.image continuous_subtype_val
  have hO : IsOpen (D.region \ S) := D.isOpen.sdiff hSc.isClosed
  have hBO : B ⊆ D.region \ S := by
    rintro x ⟨a,ha,rfl⟩
    exact ⟨hFD a ha,hSF a ha⟩
  obtain ⟨U,hU,hBU,hUO,hUc⟩ := exists_open_between_and_isCompact_closure hB hO hBO
  obtain ⟨χ,hχone,_,hχs,hχb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hUc hO hUO
  refine ⟨U,hU,fun a ha => hBU ⟨a,ha,rfl⟩,χ,hχone.mono subset_closure,
    fun x hx => (hχs hx).1,?_,hχb⟩
  exact Set.disjoint_left.mpr (fun x hxS hxχ => (hχs hxχ).2 hxS)

/-- Compact decay of the original two sources discharges the complementary
cutoff hypothesis, using all energy atoms rather than just positive source atoms. -/
theorem energy_cutoff_sources_vanish (D : Domain)
    {K : Set Plane} {L : ℝ} (A : AtomicEnergyData D K L)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 A.measureV))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 A.measureU))
    {U : Set Plane} (hU : IsOpen U) (hFU : ∀ a ∈ A.points, (a : Plane) ∈ U)
    (χ : Plane → ℝ) (hχone : EqOn χ (fun _ => 1) U) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D.region, χ x ≠ 1 →
      P (p n) (q n)*((Z n).v x)^(p n) < ε ∧
      P (p n) (q n)*((Z n).u x)^(q n) < ε := by
  have hTc : IsCompact (closure D.region \ U) := D.compact.diff hU
  have hz (a : Plane) (ha : a ∈ closure D.region \ U) (had : a ∈ closure D.region) :
      (A.measureV : Measure (closure D.region)) {⟨a,had⟩}=0 ∧
      (A.measureU : Measure (closure D.region)) {⟨a,had⟩}=0 := by
    have hnot : (⟨a,had⟩ : closure D.region) ∉ A.points := fun h => ha.2 (hFU _ h)
    rw [A.atomicV,A.atomicU]
    exact ⟨finite_dirac_sum_singleton_zero A.points _ hnot,
      finite_dirac_sum_singleton_zero A.points _ hnot⟩
  have hs := compact_sources_vanish D p q hp hq hpt hqt Z hB hμ hν hTc
    (fun _ hx => hx.1) hz
  intro ε hε
  filter_upwards [hs ε hε] with n hn x hx hχx
  exact hn x ⟨hx,subset_closure hx,fun h => hχx (hχone h)⟩

end PlanarArxiv.Concentration
