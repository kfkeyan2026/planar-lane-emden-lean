import PaperAnnulusLocalIdentification
import PaperProposition516
import PaperMulticoreEnergySubsequence
import PaperAnnulusLeastOrbit
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.AnnulusNonuniqueness Construction Multicore
local notation "E" => PlanarPDE.Plane
variable {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

theorem ShellBranch.identifies (S:ShellBranch hr hrb hg k₀ k₁) (hχ:ContDiff ℝ ∞ S.family.χ)
    (hk₀:0<k₀):S.Identifies:=by
  classical
  let D:=annulusDomain r b hr hrb
  intro p hp hpt kn hp₀ hq₀ Z a A hA ha
  let q:=fun n=>(kn n:ℝ)*p n
  have hqt:Tendsto q atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (kn n).property.1 (hp₀ n).le) (hpt.const_mul_atTop hk₀)
  have hratio:∀n,q n/p n∈Icc k₀ k₁:=by
    intro n
    change ((kn n:ℝ)*p n)/p n∈Icc k₀ k₁
    rw [mul_div_cancel_right₀ _ (hp₀ n).ne'];exact (kn n).property
  obtain ⟨_,B,_,hbound⟩:=energy_bound_of_finite_energy_limit D p q hp₀ hq₀ hpt hqt Z A.limitV
  obtain ⟨j,hj,hlarge⟩:=extraction_of_frequently_atTop
    (((hpt.eventually_gt_atTop 1).and (hqt.eventually_gt_atTop 1)).frequently)
  obtain ⟨k,_,l,hl,hkl⟩:=(isCompact_Icc:IsCompact (Icc k₀ k₁)).tendsto_subseq
    (fun n=>(kn (j n)).property)
  let J₀:=j∘l
  have hJ₀:=hj.comp hl
  obtain ⟨v,hv,hp',hq',⟨Q⟩⟩:=proposition_5_16_original D hg (annulus_preconnected hr)
    p q hpt hqt Z hk₀ hratio ⟨B,hbound⟩ J₀ hJ₀
  let J:=J₀∘v
  have hJ:=hJ₀.comp hv
  have heV:Q.atoms.measureV=A.measureV:=tendsto_nhds_unique Q.atoms.limitV (A.limitV.comp hJ.tendsto_atTop)
  have heM:=congrArg (fun μ:FiniteMeasure (closure D.region)=>(μ:Measure (closure D.region))) heV
  rw [Q.atoms.atomicV,A.atomicV] at heM
  have hpoints:Q.atoms.points=A.points:=(positive_finite_atomic_measure_unique Q.atoms.positiveV A.positiveV heM).1
  let c:Fin 1→E:=fun _=>a.val
  have hac:‖c 0‖=S.critical:=ha
  have hbase:c∈singleShell S.u S.v:=mem_singleShell.mpr (by rw [hac];exact ⟨S.radii.2.1.le,S.radii.2.2.1.le⟩)
  have hset:Q.atoms.points.image Subtype.val=Finset.univ.image c:=by
    rw [hpoints,hA]
    simp [c]
  have hk:Tendsto (fun n=>(kn (J n):ℝ)) atTop (𝓝 k):=hkl.comp hv.tendsto_atTop
  obtain ⟨β,hβ,hβs⟩:=S.family.identify_quantized_path hχ (annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num))
    (by norm_num) (by norm_num) (annulus_preconnected hr) hk₀ (p∘J) (fun n=>S.large.trans (hp (J n)))
    (fun n=>(hlarge (l (v n))).1) (hpt.comp hJ.tendsto_atTop) (kn∘J)
    (fun n=>(hlarge (l (v n))).2) hk (fun n=>Z (J n)) Q c hbase hset
  have hnorm:Tendsto (fun n=>‖β n 0‖) atTop (𝓝 S.critical):=hac ▸ (tendsto_pi_nhds.mp hβ 0).norm
  obtain ⟨n,hn,hs⟩:=(hβs.and (hnorm.eventually (Ioo_mem_nhds S.radii.2.1 S.radii.2.2.1))).exists
  exact ⟨J n,β n,mem_singleShell.mpr ⟨hs.1.le,hs.2.le⟩,hn.1,hn.2⟩

end PlanarArxiv.AnnularGreen
