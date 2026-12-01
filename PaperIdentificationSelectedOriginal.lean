import PaperIdentificationSelectedQuantized
import PaperProposition516
import PaperMulticoreEnergySubsequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.BranchSeparation
open PlanarArxiv.BoundaryGeometry.HolderGeometry
local notation "Plane" => PlanarPDE.Plane

/-- The preselected nondegenerate branch identifies every original
positive solution path with its given atomic energy support. Neither a
ratio limit nor positivity of the large-exponent cutoff is imposed on
the finite initial segment. -/
theorem selected_physical_branch_identifies {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} [NeZero N] {k₀ k₁:ℝ} {a:Fin N→Plane}
    (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) (hk₀:0<k₀) :
    F.identifies := by
  classical
  intro p hple hpt κn hp₀ hq₀ Z A himage
  let q:=fun n=>(κn n:ℝ)*p n
  have hqt:Tendsto q atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κn n).property.1 (hp₀ n).le) (hpt.const_mul_atTop hk₀)
  have hratio:∀n,q n/p n∈Icc k₀ k₁:=by
    intro n
    change ((κn n:ℝ)*p n)/p n∈Icc k₀ k₁
    rw [mul_div_cancel_right₀ _ (hp₀ n).ne']
    exact (κn n).property
  obtain ⟨_hEt,B,_hB,hbound⟩:=energy_bound_of_finite_energy_limit D p q hp₀ hq₀ hpt hqt Z A.limitV
  by_contra hn
  have hbadfreq:∃ᶠn in atTop,
      ¬sameFields (Z n) (F.W (p n) (hple n) (κn n)) ∧ 1<p n ∧ 1<q n:=
    (not_eventually.mp hn).and_eventually ((hpt.eventually_gt_atTop 1).and (hqt.eventually_gt_atTop 1))
  obtain ⟨j,hj,hbad⟩:=extraction_of_frequently_atTop hbadfreq
  obtain ⟨κ,hκI,l,hl,hκlim⟩:=(isCompact_Icc:IsCompact (Icc k₀ k₁)).tendsto_subseq'
    (Eventually.of_forall (fun n=>(κn (j n)).property)).frequently
  let J₀:=j∘l
  have hJ₀:StrictMono J₀:=hj.comp hl
  obtain ⟨k,hk,hp',hq',⟨Q⟩⟩:=proposition_5_16_original D hg hconn p q hpt hqt Z hk₀ hratio
    ⟨B,hbound⟩ J₀ hJ₀
  let J:=J₀∘k
  have hJ:StrictMono J:=hJ₀.comp hk
  have heV:Q.atoms.measureV=A.measureV:=
    tendsto_nhds_unique Q.atoms.limitV (A.limitV.comp hJ.tendsto_atTop)
  have heM:(Q.atoms.measureV:Measure (closure D.region))=(A.measureV:Measure (closure D.region)):=
    congrArg (fun μ:FiniteMeasure (closure D.region)=>(μ:Measure (closure D.region))) heV
  rw [Q.atoms.atomicV,A.atomicV] at heM
  have hpoints:Q.atoms.points=A.points:=
    (positive_finite_atomic_measure_unique Q.atoms.positiveV A.positiveV heM).1
  have htκ:Tendsto (fun n=>(κn (J n):ℝ)) atTop (𝓝 κ):=hκlim.comp hk.tendsto_atTop
  have hfinal:=selected_branch_quantized_path_identification F hholder hα hα1 hconn hk₀
    (p∘J) (fun n=>hple (J n)) (fun n=>(hbad (l (k n))).2.1) (hpt.comp hJ.tendsto_atTop)
    (κn∘J) (fun n=>(hbad (l (k n))).2.2) htκ (fun n=>Z (J n)) Q
    (by rw [hpoints]; exact himage)
  obtain ⟨n,hgood⟩:=hfinal.exists
  exact (hbad (l (k n))).1 hgood

end PlanarArxiv.Multicore
