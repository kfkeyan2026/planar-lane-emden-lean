import PaperAnnulusPeakEnumeration
import PaperAnnulusOrbitOriginal
import PaperAnnulusPolygonStrict
import PaperRobinGapOriginal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration
open PlanarArxiv.BranchSeparation PlanarArxiv.GroundStateBranches PlanarArxiv.RobinGap
open RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

/-- Boundary geometry is supplied by the actual round annulus. -/
theorem annulusC2 {r b:ℝ}(hr:0<r)(hrb:r<b):
    ∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x:=
  fun x hx=>(annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num) x hx).to_C2

theorem PolygonBranch.original_conclusion {k:ℕ} [NeZero k] {r b k₀ k₁:ℝ}
    {hr:0<r}{hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}
    (S:PolygonBranch k hr hrb hg k₀ k₁)(hk₀:0<k₀)(hk:k₀≤k₁):S.PaperConclusion:=by
  refine ⟨S.strict_energy_of_sharp_gap hk₀ hk ?_,S.uniform_energy hk₀ hk,
    S.enumerated_local_peaks hk₀ hk⟩
  intro p hp hpt κ
  have hp0(n:ℕ):0<p n:=S.family.constants.2.2.2.1.trans_le (S.large.trans (hp n))
  have hqt:Tendsto (fun n=>(κ n:ℝ)*p n) atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ n).property.1 (hp0 n).le)
    (hpt.const_mul_atTop hk₀)
  have hratio(n:ℕ):((κ n:ℝ)*p n)/p n∈Icc k₀ k₁:=by
    simpa only [mul_div_cancel_right₀ _ (hp0 n).ne'] using (κ n).property
  exact sharp_on_atoms_original hg (annulus_preconnected hr) hpt hqt
    (fun n=>S.solution (p n) (hp n) (κ n)) hk₀ hratio

/-- The original annular conclusion contains actual positive solutions,
the complete physical rotational kernel, and uniform polygon peak data. -/
structure AnnulusConclusion {r b:ℝ}(hr:0<r)(hrb:r<b)(k₀ k₁ η:ℝ):Prop where
  low_orbit:∃T:ℝ,∀p≥T,∀κ:Icc k₀ k₁,
    ∃Z₀:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p),IsLeastEnergy Z₀ ∧
      ∀Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p),
        (solutionEnergy Z≤(2-η)*minimumEnergy (annulusDomain r b hr hrb) p ((κ:ℝ)*p) ↔
          ∃θ:ℝ,sameFields Z (AnnulusNonuniqueness.rotated (annulus_rotation r b) Z₀ θ)) ∧
        (solutionEnergy Z≤(2-η)*minimumEnergy (annulusDomain r b hr hrb) p ((κ:ℝ)*p) ↔
          IsLeastEnergy Z) ∧
        (solutionEnergy Z≤(2-η)*minimumEnergy (annulusDomain r b hr hrb) p ((κ:ℝ)*p)→RotationKernel Z)
  polygons:∀(k:ℕ)(hk:2≤k),
    let :NeZero k:=⟨by omega⟩
    ∃S:PolygonBranch k hr hrb (annulusC2 hr hrb) k₀ k₁,S.PaperConclusion
  two_peaks:∃T:ℝ,∀p≥T,∀κ:Icc k₀ k₁,
    ∃Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p),
      solutionEnergy Z<2*minimumEnergy (annulusDomain r b hr hrb) p ((κ:ℝ)*p) ∧
      ∃s∈Ioo r b,∃ρ>0,∃xU xV:Fin 2→E,
        Function.Injective xU ∧Function.Injective xV ∧
        polygon s (1:Fin 2) = -polygon s (0:Fin 2) ∧∀i:Fin 2,
          CoreLocalPeak Z.u (polygon s i) ρ (xU i) ∧
          CoreLocalPeak Z.v (polygon s i) ρ (xV i)

/-- Corollary 5.18 under its original geometric and exponent-ratio
assumptions. In particular, the two-peak examples obey the strict bound
E < 2 E_min, whereas the fixed sub-double budget has just one orbit. -/
theorem corollary_5_18 {r b k₀ k₁ η:ℝ}(hr:0<r)(hrb:r<b)
    (hk₀:0<k₀)(hk:k₀≤k₁)(hη:0<η)(hη₁:η<1):
    AnnulusConclusion hr hrb k₀ k₁ η:=by
  have hpoly:∀(k:ℕ)(hk2:2≤k),
      let :NeZero k:=⟨by omega⟩
      ∃S:PolygonBranch k hr hrb (annulusC2 hr hrb) k₀ k₁,S.PaperConclusion:=by
    intro k hk2
    let :NeZero k:=⟨by omega⟩
    obtain ⟨S⟩:=polygon_branch_exists hk2 hr hrb (annulusC2 hr hrb) hk₀ hk
    exact ⟨S,S.original_conclusion hk₀ hk⟩
  refine ⟨?_,hpoly,?_⟩
  · obtain ⟨_S,T,_hT,horbit⟩:=annular_low_energy_orbit (hr:=hr) (hrb:=hrb)
      (hg:=annulusC2 hr hrb) hk₀ hk hη hη₁
    exact ⟨T,horbit⟩
  · obtain ⟨S,hS⟩:=hpoly 2 (by norm_num)
    obtain ⟨T₁,hT₁,hstrict⟩:=hS.strict_energy
    obtain ⟨T₂,_C,_hT₂,_hC,hpeaks⟩:=hS.local_peaks
    refine ⟨max T₁ T₂,?_⟩
    intro p hp κ
    have hpS:S.threshold≤p:=hT₁.trans ((le_max_left _ _).trans hp)
    obtain ⟨xU,xV,hU,hV,hpeak⟩:=hpeaks p hpS ((le_max_right _ _).trans hp) κ
    refine ⟨S.solution p hpS κ,?_,(S.radius p hpS κ).val,?_,S.family.ρ,
      S.family.constants.1,xU,xV,hU,hV,polygon_two_antipodal _,?_⟩
    · simpa only [Nat.cast_ofNat] using hstrict p hpS ((le_max_left _ _).trans hp) κ
    · exact ⟨S.radii.1.trans_le (S.radius p hpS κ).property.1,
        (S.radius p hpS κ).property.2.trans_lt S.radii.2.2⟩
    · exact fun i=>⟨(hpeak i).1,(hpeak i).2.1⟩

end PlanarArxiv.AnnularGreen
