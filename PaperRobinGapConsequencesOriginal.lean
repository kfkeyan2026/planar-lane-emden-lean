import PaperRobinGapOriginal
import PaperIdentificationSelectedOriginal
import PaperBranchActualFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.RobinGap
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual Concentration Multicore
open BranchSeparation PlanarArxiv.BoundaryGeometry.HolderGeometry PlanarArxiv.Construction
open RadialPower.Matching RadialPower.ReducedEquations
local notation "Plane" => PlanarPDE.Plane
theorem single_gap_iff_original {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ} (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {k₀ k₁:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    (he:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass)):
    Tendsto (fun n=>scaledGap (Z n) 1) atTop (𝓝 0) ↔
      ∀j:ℕ→ℕ,StrictMono j→∀(hp':∀n,0<p (j n)) (hq':∀n,0<q (j n))
      (A:EnergyAtoms D (p∘j) (q∘j) hp' hq' (fun n=>Z (j n))) (a:closure D.region),
      A.points={a} → IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a):=by
  exact single_gap_iff hg hconn hp hq Z hk₀ hr he (sharp_on_atoms_original hg hconn hp hq Z hk₀ hr)

theorem branch_at_unique_level_original {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {k:ℕ} [NeZero k] {a:Fin k→Plane} (ha:a∈admissibleConfigurations k D.region)
    (L:(Fin k→Plane)≃L[ℝ](Fin k→Plane))
    (hHess:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      L.toContinuousLinearMap a)
    (hcrit:canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg a=0)
    {v:ℝ} (hunique:UniqueCriticalLevel D hg a v):
    ∃F:SelectedPhysicalBranch D hg k₀ k₁ a,∀(p:ℕ→ℝ),Tendsto p atTop atTop→∀κ:ℕ→Icc k₀ k₁,
    ∀Z:∀n,Solution D (p n) ((κ n:ℝ)*p n),
      Tendsto (fun n=>scaledGap (Z n) k) atTop (𝓝 (valueGap D hg k v))→
      ∀ᶠn in atTop,∃hp:F.P≤p n,sameFields (Z n) (F.W (p n) hp (κ n)):=by
  obtain ⟨F⟩:=selected_physical_branch_exists D hg hholder hα hα1 hconn hk₀ hk ha L hHess hcrit
  refine ⟨F,?_⟩
  intro p hpt κ Z hgap
  have hid:=selected_physical_branch_identifies F hholder hα hα1 hconn hk₀
  by_contra h
  have hf:∃ᶠn in atTop,(¬∃hp:F.P≤p n,sameFields (Z n) (F.W (p n) hp (κ n))) ∧ F.P≤p n:=
    (not_eventually.mp h).and_eventually (hpt.eventually_ge_atTop F.P)
  obtain ⟨j,hj,hjbad⟩:=extraction_of_frequently_atTop hf
  have hp' n:0<p (j n):=F.constants.2.2.2.2.2.2.trans_le (hjbad n).2
  have hpt':=hpt.comp hj.tendsto_atTop
  have hqt':Tendsto (fun n=>(κ (j n):ℝ)*p (j n)) atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ (j n)).property.1 (hp' n).le) (hpt'.const_mul_atTop hk₀)
  have hr' n:((κ (j n):ℝ)*p (j n))/p (j n)∈Icc k₀ k₁:=by
    simpa only [mul_div_cancel_right₀ _ (hp' n).ne'] using (κ (j n)).property
  have hs:=sharp_on_atoms_original hg hconn hpt' hqt' (fun n=>Z (j n)) hk₀ hr'
  obtain ⟨n,hn⟩:=(eventual_branch_at_unique_level hg hconn hk₀ F hid hunique (p∘j)
    (fun n=>(hjbad n).2) hpt' (κ∘j) (fun n=>Z (j n)) hs (hgap.comp hj.tendsto_atTop)).exists
  exact (hjbad n).1 ⟨(hjbad n).2,hn⟩

end PlanarArxiv.RobinGap