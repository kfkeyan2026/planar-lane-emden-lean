import PaperNonlinearExteriorTruncatedBackground
import PaperNonlinearExteriorLaplacian
import PaperNonlinearExteriorSourceIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
open BoundaryGeometry.HolderGeometry DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

/-- The SAME actual correction has a closed-domain Holder extension after
cutting off its cores, with the original exponentially small size. -/
theorem actual_truncated_correction_holder {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1) (hα : 0 < α) (hα1 : α < 1) (hle : α ≤ α₀)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ξ∈K,∀i j,i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc)
    (hr : 0 < r) (hrρ : r ≤ ρ) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),∀c : Fin N × Fin 2 → ℝ,
      let a := (Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ∃U V : BoundedHolderSpace (X:=closure Ω) (F:=ℝ) α,
        (∀x : closure Ω,U x=finiteExteriorCutoff d.ξ r hr x*closedDatumExtension z.1 x) ∧
        (∀x : closure Ω,V x=finiteExteriorCutoff d.ξ r hr x*closedDatumExtension z.2 x) ∧
        ‖U‖+‖V‖ ≤ C*a := by
  let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
  obtain ⟨A,hA,hcut⟩ := finite_cutoff_poisson_estimates D N hholder hα hα1 hle hr
  obtain ⟨P,B,hP,hB,hbase⟩ := actual_nonlinear_exterior_laplacian_small hΩ hb hg
    hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc (show 0 < r/16 by positivity)
  refine ⟨P,2*A*B,hP,by positivity,?_⟩
  intro d hp z c a F hs hz hc
  obtain ⟨hui,hvi,hbound⟩ := hbase d hp z c hs hz hc
  obtain ⟨hball,hsep'⟩ := original_configuration_cutoff_geometry hρ hr hrρ
    (hinside d.ξ d.hξ) (hsep d.ξ d.hξ)
  have ha : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hp0 : 0 < d.p := by linarith [d.hp]
  have hzs : ‖z.1‖+‖z.2‖ ≤ max (2*M) Cc*a := by
    have hsum : ‖z.1‖+‖z.2‖ ≤ 2*M*a := by
      have h1 := norm_fst_le z
      have h2 := norm_snd_le z
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le)
  have hcs : (∑j,|c j|) ≤ max (2*M) Cc*a/d.p :=
    hc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le) hp0.le)
  let correction := closedSolutionCorrection d hχ.continuous z c hs hzs hcs
  obtain ⟨hPu,hPv,hfu,hfv⟩ := actual_correction_exterior_source_poisson d hχ.continuous z c hs
  have heu := poisson_pointwise_of_C2_representative hΩ (hfu.mono subset_closure) hPu hui EventuallyEq.rfl
  have hev := poisson_pointwise_of_C2_representative hΩ (hfv.mono subset_closure) hPv hvi EventuallyEq.rfl
  have hbu (x : E) (hx : x∈Ω) (hfar : ∀i,r/16 ≤ dist x (d.ξ i)) :
      |closedDatumExtension z.1 x|+|Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) x| ≤ B*a := by
    have hh := hbound x hx (fun i=>by simpa only [dist_eq_norm] using hfar i)
    nlinarith only [hh,abs_nonneg (closedDatumExtension z.2 x),
      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) x)]
  have hbv (x : E) (hx : x∈Ω) (hfar : ∀i,r/16 ≤ dist x (d.ξ i)) :
      |closedDatumExtension z.2 x|+|Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) x| ≤ B*a := by
    have hh := hbound x hx (fun i=>by simpa only [dist_eq_norm] using hfar i)
    nlinarith only [hh,abs_nonneg (closedDatumExtension z.1 x),
      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) x)]
  obtain ⟨U,hUe,hUn⟩ := (hcut d.ξ hball hsep' _ _ hfu correction.hφ correction.hφzero
    hui (fun x hx=>(heu x hx).1) (B*a) (mul_nonneg hB.le ha.le) hbu).1
  obtain ⟨V,hVe,hVn⟩ := (hcut d.ξ hball hsep' _ _ hfv correction.hψ correction.hψzero
    hvi (fun x hx=>(hev x hx).1) (B*a) (mul_nonneg hB.le ha.le) hbv).1
  refine ⟨U,V,hUe,hVe,?_⟩
  calc
    _ ≤ A*(B*a)+A*(B*a) := add_le_add hUn hVn
    _ = _ := by ring

end PlanarArxiv.Construction
