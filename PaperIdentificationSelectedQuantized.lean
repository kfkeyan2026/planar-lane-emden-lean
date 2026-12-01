import PaperIdentificationQuantizedCenters
import PaperIdentificationOrderedEnumeration
import PaperIdentificationSolutionClosedPair
import PaperBranchSelectedIsolation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.BranchSeparation
open PlanarArxiv.BoundaryGeometry.HolderGeometry
local notation "Plane" => PlanarPDE.Plane

theorem selected_branch_quantized_path_identification {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→Plane}
    (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) (hk₀:0<k₀)
    (p:ℕ→ℝ) (hple:∀n,F.P≤p n) (hp:∀n,1<p n) (hpt:Tendsto p atTop atTop)
    (κn:ℕ→Icc k₀ k₁) (hq:∀n,1<(κn n:ℝ)*p n)
    {κ:ℝ} (hκ:Tendsto (fun n=>(κn n:ℝ)) atTop (𝓝 κ))
    {hp₀:∀n,0<p n} {hq₀:∀n,0<(κn n:ℝ)*p n}
    (Z:∀n,Solution D (p n) ((κn n:ℝ)*p n))
    (Q:QuantizedFiniteCores D hg p (fun n=>(κn n:ℝ)*p n) hp₀ hq₀ Z k₀ k₁)
    (himage:Q.atoms.points.image Subtype.val=Finset.univ.image a) :
    ∀ᶠn in atTop,sameFields (Z n) (F.W (p n) (hple n) (κn n)) := by
  classical
  obtain ⟨hR,hρ,hH,hCg,hCc,hCf,hP⟩:=F.constants
  have had:=F.admissible (mem_closedBall_self hR.le)
  have hinj:Function.Injective a:=by
    intro i j he
    by_contra hn
    exact had.2 i j hn he
  obtain ⟨hcard,e,he⟩:=ordered_energy_atom_enumeration D Q.atoms.points a hinj had.1 himage
  subst N
  have heq:(fun i:Fin Q.atoms.points.card=>(e i).val.val)=a:=funext he
  have hqt:Tendsto (fun n=>(κn n:ℝ)*p n) atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κn n).property.1 (hp₀ n).le) (hpt.const_mul_atTop hk₀)
  have hdiv (n:ℕ):((κn n:ℝ)*p n)/p n=(κn n:ℝ):=mul_div_cancel_right₀ _ (hp₀ n).ne'
  have hratio:∀n,((κn n:ℝ)*p n)/p n∈Icc k₀ k₁:=fun n=>(hdiv n).symm ▸ (κn n).property
  obtain ⟨hm,hσ,hσ2,hη,hη1,hηm⟩:=F.parameters
  have ha:(fun i:Fin Q.atoms.points.card=>(e i).val.val)∈interior (closedBall a F.R):=by
    rw [heq,interior_closedBall a hR.ne']
    exact mem_ball_self hR
  obtain ⟨β,_hβt,hβ⟩:=Q.same_family_centers_tendsto hconn hp hq hpt hqt hk₀ hratio
    (by simpa only [hdiv] using hκ) F.interval e hholder hα hα1
    hm hρ hH hCg.le (isCompact_closedBall a F.R) (convex_closedBall a F.R) F.admissible
    F.inside F.separate hσ hσ2 hη hη1 hηm F.cutoffSmooth F.cutoffNear F.cutoffRange F.cutoffZero
    (fun n=>F.A (p n) (hple n)) ha
  filter_upwards [hβ] with n hn
  have hkn:(⟨((κn n:ℝ)*p n)/p n,hratio n⟩:Icc k₀ k₁)=κn n:=Subtype.ext (hdiv n)
  rw [hkn] at hn
  have hb:(β n:Fin Q.atoms.points.card→Plane)∈ball a F.R:=by
    simpa only [interior_closedBall a hR.ne'] using hn.1
  obtain ⟨ζ,_hζ,hunique⟩:=F.unique_zero (p n) (hple n) (κn n)
  have hbeq:β n=F.Ξ (p n) (hple n) (κn n):=by
    apply Subtype.ext
    have hh:(⟨β n,hb⟩:ball a F.R)=
        ⟨F.Ξ (p n) (hple n) (κn n),F.center_in_ball (p n) (hple n) (κn n)⟩:=
      (hunique ⟨β n,hb⟩ hn.2.2.2.2).trans
        (hunique ⟨F.Ξ (p n) (hple n) (κn n),F.center_in_ball (p n) (hple n) (κn n)⟩
          (F.center_zero (p n) (hple n) (κn n))).symm
    exact congrArg (fun z:ball a F.R=>(z:Fin Q.atoms.points.card→Plane)) hh
  have hpair:solutionClosedPair (Z n)=((F.A (p n) (hple n)).a (κn n,β n)).correctedClosedPair:=
    (solutionClosedPair_eq_fields_iff (F.A (p n) (hple n)) (κn n) (β n) (Z n)).mpr
      ⟨hn.2.1,hn.2.2.1⟩
  rw [hbeq] at hpair
  constructor
  · intro x hx
    have hh:=congrArg (fun z:((closure D.region→ᵇℝ)×(closure D.region→ᵇℝ))=>z.1 ⟨x,hx⟩) hpair
    exact hh.trans (F.physical (p n) (hple n) (κn n) ⟨x,hx⟩).1
  · intro x hx
    have hh:=congrArg (fun z:((closure D.region→ᵇℝ)×(closure D.region→ᵇℝ))=>z.2 ⟨x,hx⟩) hpair
    exact hh.trans (F.physical (p n) (hple n) (κn n) ⟨x,hx⟩).2

end PlanarArxiv.Multicore
