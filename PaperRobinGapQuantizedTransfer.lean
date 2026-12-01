import PaperIdentificationSelectedOriginal
import PaperRobinGapUniqueLevel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open PlanarPDE.NormalizedBoundary Concentration Multicore
local notation "E" => PlanarPDE.Plane

theorem sharp_on_atoms_of_quantized_subsequences {D:Domain}
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    {p q:ℕ→ℝ} (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop) (Z:∀n,Solution D (p n) (q n))
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    (hpath:∀(J:ℕ→ℕ),StrictMono J→(∀n,1<p (J n))→(∀n,1<q (J n))→∀κ∈Icc k₀ k₁,
      Tendsto (fun n=>q (J n)/p (J n)) atTop (𝓝 κ)→
      ∀(hp:∀n,0<p (J n))(hq:∀n,0<q (J n))
      (Q:QuantizedFiniteCores D hg (p∘J) (q∘J) hp hq (fun n=>Z (J n)) k₀ k₁)
      (k:ℕ) (a:Fin k→E),Function.Injective a→(∀i,a i∈D.region)→
      (∀z:closure D.region,z∈Q.atoms.points ↔ ∃i,a i=z)→
      ∃v:ℕ→ℕ,StrictMono v ∧ Tendsto (fun n=>scaledGap (Z (J (v n))) k) atTop
        (𝓝 (valueGap D hg k (actualInteractionEnergy D hg a)))) : SharpOnAtoms hg Z:=by
  intro j hj hp hq A k a ha hi hpoint
  obtain ⟨_,B,_,hbound⟩:=energy_bound_of_finite_energy_limit D (p∘j) (q∘j) hp hq
    (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) (fun n=>Z (j n)) A.limitV
  apply tendsto_of_strictMono_further
  intro l hl
  have hlarge:=((hpt.comp (hj.comp hl).tendsto_atTop).eventually_gt_atTop 1).and
    ((hqt.comp (hj.comp hl).tendsto_atTop).eventually_gt_atTop 1)
  obtain ⟨t,ht,hgt⟩:=extraction_of_frequently_atTop hlarge.frequently
  obtain ⟨κ,hκI,s,hs,hκlim⟩:=(isCompact_Icc:IsCompact (Icc k₀ k₁)).tendsto_subseq
    (fun n=>hr (j (l (t n))))
  let u:=l ∘ t ∘ s
  have hu:=hl.comp (ht.comp hs)
  obtain ⟨r,hr₁,hp',hq',⟨Q⟩⟩:=proposition_5_16_original D hg hconn (p∘j) (q∘j)
    (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) (fun n=>Z (j n)) hk₀ (fun n=>hr (j n))
    ⟨B,hbound⟩ u hu
  let J:=j ∘ u ∘ r
  have hJ:=hj.comp (hu.comp hr₁)
  have heV:Q.atoms.measureV=A.measureV:=tendsto_nhds_unique Q.atoms.limitV (A.limitV.comp (hu.comp hr₁).tendsto_atTop)
  have heM:=congrArg (fun μ:FiniteMeasure (closure D.region)=>(μ:Measure (closure D.region))) heV
  rw [Q.atoms.atomicV,A.atomicV] at heM
  have hsame:Q.atoms.points=A.points:=(positive_finite_atomic_measure_unique Q.atoms.positiveV A.positiveV heM).1
  obtain ⟨v,hv,hlim⟩:=hpath J hJ (fun n=>(hgt (s (r n))).1) (fun n=>(hgt (s (r n))).2)
    κ hκI (hκlim.comp hr₁.tendsto_atTop) hp' hq' Q k a ha hi (by simpa only [hsame] using hpoint)
  exact ⟨t ∘ s ∘ r ∘ v,ht.comp (hs.comp (hr₁.comp hv)),hlim⟩

end PlanarArxiv.RobinGap
