import PaperBranchActualFamily
import PaperBranchVaryingRatio

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.BoundaryGeometry.HolderGeometry PlanarArxiv.Multicore
local notation "Plane" => PlanarPDE.Plane

variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} [NeZero N] {k₀ k₁:ℝ} {a:Fin N→Plane}

theorem SelectedPhysicalBranch.peak_patterns (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    (hk₀:0<k₀) (p:ℕ→ℝ) (hp:∀n,F.P≤p n) (hpt:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {k:ℝ} (ht:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 k)) :
    PeakPattern D (Finset.univ.image a) (fun n=>(F.W (p n) (hp n) (κ n)).u) (Real.exp (1/(1+k))) ∧
    PeakPattern D (Finset.univ.image a) (fun n=>(F.W (p n) (hp n) (κ n)).v) (Real.exp (k/(1+k))) := by
  have ha:=mem_closedBall_self (x:=a) F.constants.1.le
  have hsmall : 2*F.ρ≤4*F.ρ:=by linarith [F.constants.2.1]
  exact selected_both_peak_patterns D _ hg hholder hα hα1 F.B F.Ξ a (F.admissible ha).1
    F.outer_limit F.local_peaks hk₀ p (fun n=>(κ n:ℝ)*p n) hp hpt κ ht
    (fun n=>F.W (p n) (hp n) (κ n)) (fun n=>(F.fields _ _ _).1) (fun n=>(F.fields _ _ _).2)
    F.constants.2.1 (fun i=>(ball_subset_ball hsmall).trans (F.inside a ha i))
    (fun i j hij=>(F.separate a ha i j hij).mono (ball_subset_ball hsmall) (ball_subset_ball hsmall))

/-- The precise identification implication used by the branch separation
and ground-state corollaries. The atoms and the competing solution are
given, and the branch was fixed before the path of exponents. -/
def SelectedPhysicalBranch.identifies (F:SelectedPhysicalBranch D hg k₀ k₁ a) : Prop :=
  ∀ (p:ℕ→ℝ) (hp:∀n,F.P≤p n),Tendsto p atTop atTop → ∀ (κ:ℕ→Icc k₀ k₁)
    (hp₁:∀n,0<p n) (hq₁:∀n,0<(κ n:ℝ)*p n) (Z:∀n,Solution D (p n) ((κ n:ℝ)*p n))
    (A:EnergyAtoms D p (fun n=>(κ n:ℝ)*p n) hp₁ hq₁ Z),
    A.points.image Subtype.val=Finset.univ.image a →
    ∀ᶠn in atTop,sameFields (Z n) (F.W (p n) (hp n) (κ n))

omit [NeZero N] in
theorem SelectedPhysicalBranch.identifies_path (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    (hid:F.identifies) (p:ℕ→ℝ) (hp:∀n,F.P≤p n) (hpt:Tendsto p atTop atTop) (κ:ℕ→Icc k₀ k₁)
    (Z:∀n,Solution D (p n) ((κ n:ℝ)*p n)) :
    IdentifiesAt hg Z (fun n=>F.W (p n) (hp n) (κ n)) (Finset.univ.image a) k₀ k₁ :=
  fun j hj hp₁ hq₁ Q=>hid (p∘j) (fun n=>hp (j n)) (hpt.comp hj.tendsto_atTop) (κ∘j) hp₁ hq₁
    (fun n=>Z (j n)) Q.atoms

theorem SelectedPhysicalBranch.isolation_of_identification (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    (hconn:IsPreconnected D.region) (hk₀:0<k₀) (hid:F.identifies) {d:ℝ} (hd:d<1) :
    ∃Q:ℝ,F.P≤Q ∧ ∀p hp,Q≤p→∀(κ:Icc k₀ k₁) (Z:Solution D p ((κ:ℝ)*p)),
      min (componentDistance D Z.u (F.W p hp κ).u) (componentDistance D Z.v (F.W p hp κ).v)≤d →
        sameFields Z (F.W p hp κ) := by
  apply uniform_isolation_of_path_contradiction F.W
  intro p hp hpt hpos κ k hk ht Z hne hclose
  let q:=fun n=>(κ n:ℝ)*p n
  have hqt:Tendsto q atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ n).property.1 (hpos n).le) (hpt.const_mul_atTop hk₀)
  have he (n:ℕ):q n/p n=(κ n:ℝ):=mul_div_cancel_right₀ _ (hpos n).ne'
  obtain ⟨hu,hv⟩:=F.peak_patterns hholder hα hα1 hk₀ p hp hpt κ ht
  have ha:=F.admissible (mem_closedBall_self F.constants.1.le)
  have hS:∀b∈Finset.univ.image a,b∈D.region:=by
    intro b h
    obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp h
    exact ha.1 i
  exact no_distinct_close_path hg hconn hpos hpt hqt Z (fun n=>F.W (p n) (hp n) (κ n))
    hk₀ (fun n=>(he n) ▸ (κ n).property) (hk₀.trans_le hk.1) (by simpa only [he] using ht)
    hd hS hu hv (F.identifies_path hid p hp hpt κ Z) hne hclose

theorem SelectedPhysicalBranch.distances_of_identification (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    (hconn:IsPreconnected D.region) (hk₀:0<k₀) (hid:F.identifies)
    (p:ℕ→ℝ) (hp:∀n,F.P≤p n) (hpt:Tendsto p atTop atTop) (κ:ℕ→Icc k₀ k₁)
    (Z:∀n,Solution D (p n) ((κ n:ℝ)*p n))
    (hE:∃B:ℝ,∀n,PlanarArxiv.P (p n) ((κ n:ℝ)*p n)*solutionEnergy (Z n)≤B)
    (hne:∀n,¬sameFields (Z n) (F.W (p n) (hp n) (κ n))) :
    Tendsto (fun n=>
      (componentDistance D (Z n).u (F.W (p n) (hp n) (κ n)).u-Real.exp (1/(1+(κ n:ℝ))),
       componentDistance D (Z n).v (F.W (p n) (hp n) (κ n)).v-Real.exp ((κ n:ℝ)/(1+(κ n:ℝ))))) atTop (𝓝 (0,0)) := by
  have hpos (n:ℕ):0<p n:=F.constants.2.2.2.2.2.2.trans_le (hp n)
  let q:=fun n=>(κ n:ℝ)*p n
  have hqt:Tendsto q atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ n).property.1 (hpos n).le) (hpt.const_mul_atTop hk₀)
  have he (n:ℕ):q n/p n=(κ n:ℝ):=mul_div_cancel_right₀ _ (hpos n).ne'
  have hpat (j:ℕ→ℕ) (hj:StrictMono j) (k:ℝ) (_hk:k∈Icc k₀ k₁)
      (ht:Tendsto (fun n=>q (j n)/p (j n)) atTop (𝓝 k)):=
    F.peak_patterns hholder hα hα1 hk₀ (p∘j) (fun n=>hp (j n)) (hpt.comp hj.tendsto_atTop) (κ∘j)
      (by simpa only [he,Function.comp_apply] using ht)
  have hh:=bounded_varying_ratio_distances (q:=q) hg hconn hpt hqt Z (fun n=>F.W (p n) (hp n) (κ n))
    hk₀ (fun n=>(he n) ▸ (κ n).property) hE hpat (F.identifies_path hid p hp hpt κ Z) hne
  simpa only [he] using hh

end PlanarArxiv.BranchSeparation
