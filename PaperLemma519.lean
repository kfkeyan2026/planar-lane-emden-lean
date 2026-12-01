import PaperFiniteSuperlevelNoDivergence
import PaperC2HolderSmallSlope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Lemma 5.19 on the actual bounded connected C² domain. Both original
peaks are bounded, and either fixed component has a strict finite-superlevel
condition on every compact closed-domain target. No ratio or energy bound is assumed. -/
theorem lemma_5_19 (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n))
    (hpeaks:∃M:ℝ,∀n,peak D (Z n).u+peak D (Z n).v ≤ M)
    (S:Finset Plane) (hS:∀a∈S,a∈D.region)
    (hfinite:FiniteSuperlevelBelowOne D.region S (fun n=>(Z n).u) ∨
      FiniteSuperlevelBelowOne D.region S (fun n=>(Z n).v)) :
    ∃B:ℝ,0<B ∧ ∀n,P (p n) (q n)*solutionEnergy (Z n) ≤ B := by
  classical
  obtain ⟨M,hpeak⟩ := hpeaks
  have hM : 0 ≤ M := by
    have h1 := peak_pos D (Z 0).continuous_u (Z 0).positive_u
    have h2 := peak_pos D (Z 0).continuous_v (Z 0).positive_v
    linarith [hpeak 0]
  have hu (n:ℕ) (x:Plane) (hx:x∈D.region) : (Z n).u x ≤ M := by
    have hh := le_peak D (Z n).continuous_u (subset_closure hx)
    have h2 := peak_pos D (Z n).continuous_v (Z n).positive_v
    linarith [hpeak n]
  have hv (n:ℕ) (x:Plane) (hx:x∈D.region) : (Z n).v x ≤ M := by
    have hh := le_peak D (Z n).continuous_v (subset_closure hx)
    have h2 := peak_pos D (Z n).continuous_u (Z n).positive_u
    linarith [hpeak n]
  let F : Finset (closure D.region) := S.attach.image
    (fun a=>⟨a.val,subset_closure (hS a.val a.property)⟩)
  have hF : ∀a∈F,(a:Plane)∈D.region := by
    intro a ha
    obtain ⟨b,_hb,rfl⟩ := Finset.mem_image.mp ha
    exact hS b.val b.property
  have hFS : F.image Subtype.val=S := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_hb,rfl⟩ := Finset.mem_image.mp ha
      exact hax ▸ b.property
    · intro hx
      refine Finset.mem_image.mpr ⟨⟨x,subset_closure (hS x hx)⟩,?_,rfl⟩
      exact Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩
  have hbounded : BddAbove (Set.range (fun n=>P (p n) (q n)*solutionEnergy (Z n))) := by
    rcases hfinite with hfu|hfv
    · have hb := finite_superlevel_energy_bddAbove D hg hconn q p hqt hpt (fun n=>(Z n).exchange)
        hM hv hu F hF (by rw [hFS]; exact hfu)
      have he : (fun n=>P (q n) (p n)*solutionEnergy (Z n).exchange)=
          (fun n=>P (p n) (q n)*solutionEnergy (Z n)) := by
        funext n
        rw [LeastEnergy.solutionEnergy_exchange]
        unfold P
        ring
      rwa [he] at hb
    · exact finite_superlevel_energy_bddAbove D hg hconn p q hpt hqt Z hM hu hv F hF
        (by simpa only [hFS] using hfv)
  obtain ⟨B,hB⟩ := hbounded
  exact ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n=>(hB ⟨n,rfl⟩).trans (le_max_left _ _)⟩

/-- Literal finite-set version of the paper, with the original C²,α boundary
and no sign restriction on the finitely many initial exponents. -/
theorem lemma_5_19_original (D:Domain) {α:NNReal}
    (hgraph:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n))
    (hpeaks:∃M:ℝ,∀n,peak D (Z n).u+peak D (Z n).v ≤ M)
    (S:Set Plane) (hS:S.Finite) (hSD:S⊆D.region)
    (hfinite:FiniteSuperlevelBelowOne D.region hS.toFinset (fun n=>(Z n).u) ∨
      FiniteSuperlevelBelowOne D.region hS.toFinset (fun n=>(Z n).v)) :
    ∃B:ℝ,0<B ∧ ∀n,P (p n) (q n)*solutionEnergy (Z n) ≤ B :=
  lemma_5_19 D (fun x hx=>(hgraph x hx).to_C2) hconn p q hpt hqt Z hpeaks
    hS.toFinset (fun a ha=>hSD (by simpa only [Set.Finite.mem_toFinset] using ha)) hfinite

end PlanarArxiv.Concentration
