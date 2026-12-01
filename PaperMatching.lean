import PaperPerron
import MatchingComplete
import PDELibNextR25.Bubble.HarmonicDiagonalC2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open RadialPower RadialPower.Matching
open PDELibNextR25 PDELibNextR25.PlanarGreenRobin
open scoped Topology ContDiff
namespace PlanarArxiv.Perron
local notation "P" => EuclideanSpace ℝ (Fin 2)
private abbrev chart := complexPlaneIsometry.symm

/-- The observation point is the first argument, as in the matching system. -/
def green (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (x ξ : P) := kernel (domain D hg) (chart ξ) (chart x)

def robinValue (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (x : P) := robin (domain D hg) (chart x)

private theorem chart_mem (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {x : P} (hx : x∈D.region) : chart x ∈ (domain D hg).region := by
  change complexPlaneIsometry (complexPlaneIsometry.symm x) ∈ D.region
  rwa [complexPlaneIsometry.apply_symm_apply]

theorem robin_C1 (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {x : P} (hx : x∈D.region) : ContDiffAt ℝ 1 (robinValue D hg) x := by
  let A := domain D hg
  have hm := chart_mem D hg hx
  have h := ((HarmonicDiagonalC2.robin_contDiffOn_two A) _ hm).contDiffAt (A.isOpen.mem_nhds hm)
  exact (h.of_le (by norm_num : (1:ℕ∞ω)≤2)).comp x chart.toContinuousLinearEquiv.contDiff.contDiffAt

theorem green_C1 (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {x ξ : P} (hx : x∈D.region) (hξ : ξ∈D.region) (hne : x≠ξ) :
    ContDiffAt ℝ 1 (fun w : P×P=>green D hg w.1 w.2) (x,ξ) := by
  let A := domain D hg
  have hm : (chart ξ,chart x) ∈ A.region ×ˢ A.region := ⟨chart_mem D hg hξ,chart_mem D hg hx⟩
  have hH := ((HarmonicDiagonalC2.regularLift_joint_contDiffOn_two A) _ hm).contDiffAt
    ((A.isOpen.prod A.isOpen).mem_nhds hm)
  have hJ : ContDiff ℝ 1 (fun w : P×P=>(chart w.2,chart w.1)) :=
    (chart.toContinuousLinearEquiv.contDiff.comp contDiff_snd).prodMk
      (chart.toContinuousLinearEquiv.contDiff.comp contDiff_fst)
  have hreg := (hH.of_le (by norm_num : (1:ℕ∞ω)≤2)).comp (x,ξ) hJ.contDiffAt
  have hne' : chart x - chart ξ ≠ 0 := sub_ne_zero.mpr (fun h=>hne (chart.injective h))
  have hd : ContDiffAt ℝ 1 (fun w : P×P=>chart w.1-chart w.2) (x,ξ) :=
    ((chart.toContinuousLinearEquiv.contDiff.comp contDiff_fst).sub
      (chart.toContinuousLinearEquiv.contDiff.comp contDiff_snd)).contDiffAt
  have hn := (contDiffAt_norm ℝ hne').comp (x,ξ) hd
  exact (((hn.log (norm_ne_zero_iff.mpr hne')).neg.div_const _).sub (hreg.neg.div_const _))

/-- The original matching equations with canonical Green and Robin data
    obtained from the C² boundary charts. The estimates include one
    configuration derivative on a common neighborhood of the compact set. -/
theorem proposition_3_11 {n : ℕ} (D : PlanarPDE.Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁)
    {K : Set (Fin n→P)} (hK : IsCompact K) (hsub : K⊆admissibleConfigurations n D.region) :
    let R := robinValue D hg
    let G := green D hg
    ∃ (U : Set (Fin n → P)) (p₀ C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n D.region ∧
      0<p₀ ∧ 0<C ∧ ∀ p κ : ℝ,p₀≤p → κ∈Icc k₀ k₁ →
        1<p ∧ 1<κ*p ∧ ∃ z : (Fin n → P) → (Fin n → ℝ×ℝ),
          ContDiffOn ℝ 1 z U ∧ ∀ ξ∈U,
            ContDiffAt ℝ 1 z ξ ∧ ‖z ξ-leadingConfiguration κ R G ξ‖≤C/p ∧
            ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
            ‖fderiv ℝ (fun η=>z η-leadingConfiguration κ R G η) ξ‖≤C/p ∧
            ∀ y : Fin n → ℝ×ℝ, ‖y-leadingConfiguration κ R G ξ‖≤1 →
              matchingSystem p κ R G ξ y=0 → y=z ξ := by
  dsimp only
  obtain ⟨m,l,u,_hm,hJ⟩ := matching_parameter_interval_exists hk₀ hk
  obtain ⟨U,hU,hKU,hUc,hUa⟩ := compact_configuration_neighborhood D.isOpen hK hsub
  obtain ⟨p₀,C,hp,hC,hbranch⟩ := actual_matching_branch_on_open
    (R:=robinValue D hg) (G:=green D hg) hJ hk₀ hk hU hUc
    (fun ξ hξ i=>robin_C1 D hg ((hUa hξ).1 i))
    (fun ξ hξ i j hij=>green_C1 D hg ((hUa hξ).1 i) ((hUa hξ).1 j) ((hUa hξ).2 i j hij))
  exact ⟨U,p₀,C,hU,hKU,hUa,hp,hC,hbranch⟩

end PlanarArxiv.Perron
