import PaperIdentificationMatchingDistance
import PaperActualLinearBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialPower.Matching
open PlanarArxiv.Construction
local notation "Plane" => PlanarPDE.Plane

theorem canonical_matching_system_eq_actual (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} (p κ:ℝ) (ξ:Fin N→Plane) (hξ:∀i,ξ i∈D.region) (z:Fin N→ℝ×ℝ) :
    matchingSystem p κ (canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      (fun x y=>canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,y)) ξ z=
      matchingSystem p κ (Perron.robinValue D hg) (Perron.green D hg) ξ z := by
  funext i
  simp only [matchingSystem,canonicalRobin_eq_actual D hg (hξ _),
    canonicalGreen_eq_actual D hg (hξ _)]

/-- The comparison uses the state of the given physical construction
background, without choosing a new matching branch. -/
theorem given_background_matching_distance (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg Cr m l u:ℝ} {K:Set (Fin N→Plane)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hK:IsCompact K) (hinside:∀ξ∈K,∀i,ξ i∈D.region)
    (hinj:∀ξ∈K,Function.Injective ξ)
    {p q:ℕ→ℝ} (hpt:Tendsto p atTop atTop) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (ξ:ℕ→Fin N→Plane)
    (d:ℕ→ActualLinearBackground D.isOpen (D.compact.isBounded.subset subset_closure) hg
      k₀ k₁ ρ H Cg Cr m K)
    (hdata:∀ᶠn in atTop,(d n).p=p n ∧ (d n).κ=q n/p n ∧ (d n).ξ=ξ n)
    (z:ℕ→Fin N→ℝ×ℝ)
    (hz:∃C>0,∀ᶠn in atTop,‖z n‖≤C)
    (hsmall:ExpSmall p (fun n=>‖matchingSystem (p n) (q n/p n)
      (Perron.robinValue D hg) (Perron.green D hg) (ξ n) (z n)‖)) :
    ExpSmall p (fun n=>‖z n-(d n).z‖) := by
  have hξ:∀ᶠn in atTop,ξ n∈K:=hdata.mono (fun n hn=>hn.2.2 ▸ (d n).hξ)
  have hR:∀x∈K,∀i,ContDiffAt ℝ 1 (Perron.robinValue D hg) (x i):=by
    intro x hx i
    exact ((Perron.robinValue_C2 D hg).contDiffAt (D.isOpen.mem_nhds (hinside x hx i))).of_le (by norm_num)
  have hG:∀x∈K,∀i j,i≠j → ContDiffAt ℝ 1
      (fun y:Plane×Plane=>Perron.green D hg y.1 y.2) (x i,x j):=by
    intro x hx i j hij
    exact Perron.green_C1 D hg (hinside x hx i) (hinside x hx j) (fun he=>hij (hinj x hx he))
  apply matching_zero_exponential_distance hJ hk₀ hk hK hR hG hpt
    (Eventually.of_forall hratio) ξ hξ z (fun n=>(d n).z) hz
  · refine ⟨1+|H|,by positivity,Eventually.of_forall (fun n=>?_)⟩
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change max |((d n).z i).1| |((d n).z i).2|≤1+|H|
    have hh:=max_le ((d n).hz i).1 ((d n).hz i).2
    exact hh.trans (by linarith [le_abs_self H])
  · filter_upwards [hdata] with n hn
    have hh:=(d n).hmatch
    rw [canonical_matching_system_eq_actual D hg _ _ _ (hinside _ (d n).hξ) _,
      hn.1,hn.2.1,hn.2.2] at hh
    exact hh
  · exact hsmall

end PlanarArxiv.Multicore
