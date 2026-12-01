import PaperBranchSequenceIdentification
import PaperMinimumEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

/-- An energy gap below twice the minimum leaves exactly one actual
energy atom in every finite-core extraction. Its Robin gradient vanishes. -/
theorem QuantizedFiniteCores.single_of_subdouble {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x} (hconn:IsPreconnected D.region)
    {p q:ℕ→ℝ} {hp:∀n,0<p n} {hq:∀n,0<q n} (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    {Z:∀n,Solution D (p n) (q n)} {k₀ k₁ η:ℝ} (Q:QuantizedFiniteCores D hg p q hp hq Z k₀ k₁)
    (hη:0<η) (hbudget:∀n,solutionEnergy (Z n)≤(2-η)*minimumEnergy D (p n) (q n)) :
    ∃a:closure D.region,Q.atoms.points={a} ∧ (a:E)∈D.region ∧ DeGiorgi.smoothGradField (Perron.robinValue D hg) a=0 := by
  have hmin:=minimumEnergy_scaled_tendsto D hg hconn p q hpt hqt
  have hbound (n:ℕ):P (p n) (q n)*solutionEnergy (Z n)≤(2-η)*(P (p n) (q n)*minimumEnergy D (p n) (q n)):=by
    have hP:0≤P (p n) (q n):=by unfold P; positivity [hp n,hq n]
    linarith only [mul_le_mul_of_nonneg_left (hbudget n) hP]
  have hle:=le_of_tendsto_of_tendsto' Q.energy_limit (hmin.const_mul (2-η)) hbound
  change atomMass*(Q.atoms.points.card:ℝ)≤(2-η)*atomMass at hle
  have hlt:(Q.atoms.points.card:ℝ)<2:=by nlinarith only [hle,atomMass_pos,mul_pos atomMass_pos hη]
  have hlt':Q.atoms.points.card<2:=by exact_mod_cast hlt
  have hpos:=Finset.card_pos.mpr Q.nonempty
  obtain ⟨a,ha⟩:=Finset.card_eq_one.mp (show Q.atoms.points.card=1 by omega)
  have hmem:a∈Q.atoms.points:=by simp [ha]
  exact ⟨a,ha,Q.atoms.inside a hmem,by simpa [ha] using Q.balance a hmem⟩

theorem subdouble_finite_core_extraction (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) (p q:ℕ→ℝ) (hp:∀n,0<p n) (hq:∀n,0<q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop) (Z:∀n,Solution D (p n) (q n))
    {k₀ k₁ η:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁) (hη:0<η)
    (hbudget:∀n,solutionEnergy (Z n)≤(2-η)*minimumEnergy D (p n) (q n))
    (j:ℕ→ℕ) (hj:StrictMono j) :
    ∃l:ℕ→ℕ,StrictMono l ∧ ∃Q:QuantizedFiniteCores D hg (p∘j∘l) (q∘j∘l)
      (fun n=>hp (j (l n))) (fun n=>hq (j (l n))) (fun n=>Z (j (l n))) k₀ k₁,
      ∃a:closure D.region,Q.atoms.points={a} ∧ (a:E)∈D.region ∧ DeGiorgi.smoothGradField (Perron.robinValue D hg) a=0 := by
  have hm:=(minimumEnergy_scaled_tendsto D hg hconn p q hpt hqt).const_mul (2-η)
  obtain ⟨B,hB⟩:=hm.bddAbove_range
  have hE (n:ℕ):P (p n) (q n)*solutionEnergy (Z n)≤B:=by
    have hP:0≤P (p n) (q n):=by unfold P; positivity [hp n,hq n]
    have hb:=hB (mem_range_self n)
    change (2-η)*(P (p n) (q n)*minimumEnergy D (p n) (q n))≤B at hb
    linarith only [hb,mul_le_mul_of_nonneg_left (hbudget n) hP]
  obtain ⟨l,hl,_hp,_hq,⟨Q⟩⟩:=proposition_5_16_original D hg hconn p q hpt hqt Z hk₀ hr ⟨B,hE⟩ j hj
  exact ⟨l,hl,Q,Q.single_of_subdouble hconn (hpt.comp (hj.comp hl).tendsto_atTop)
    (hqt.comp (hj.comp hl).tendsto_atTop) hη (fun n=>hbudget _)⟩

end PlanarArxiv.Multicore
