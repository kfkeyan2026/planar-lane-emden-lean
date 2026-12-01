import PaperIdentificationOrderedProperty
import PaperIdentificationConcreteFamily
import PaperIdentificationEnergyOriginal
import PaperIdentificationSelectedOriginal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.Construction PlanarArxiv.BoundaryGeometry.HolderGeometry
local notation "Plane" => PlanarPDE.Plane

/-- Original Theorem 1.5. Every prescribed subsequence has a further
subsequence with the genuine quantized energy measures and critical
configuration, the logarithmic energy correction, and unique ordered
representation in every preselected admissible construction family.
The final property is available after every further subsequence, in
particular after deleting the finite segment below a family's threshold. -/
theorem theorem_1_5_original (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {k₀ k₁:ℝ} (hk₀:0<k₀)
    (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hB:∃B:ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B)
    (j:ℕ→ℕ) (hj:StrictMono j) :
    ∃k:ℕ→ℕ,∃hk:StrictMono k,
      ∃hp:∀n,1<p (j (k n)),∃hq:∀n,1<q (j (k n)),
      ∃κ∈Icc k₀ k₁,Tendsto (fun n=>q (j (k n))/p (j (k n))) atTop (𝓝 κ) ∧
      ∃Q:QuantizedFiniteCores D hg (fun n=>p (j (k n))) (fun n=>q (j (k n)))
        (fun n=>zero_lt_one.trans (hp n)) (fun n=>zero_lt_one.trans (hq n))
        (fun n=>Z (j (k n))) k₀ k₁,
        (∃C>0,∀ᶠn in atTop,
          |P (p (j (k n))) (q (j (k n)))*solutionEnergy (Z (j (k n)))/
            (atomMass*(Q.atoms.points.card:ℝ))-
            (1-2*Real.log (P (p (j (k n))) (q (j (k n))))/
              P (p (j (k n))) (q (j (k n))))|
            ≤C/P (p (j (k n))) (q (j (k n)))) ∧
        Q.OrderedIdentification (fun n=>hratio (j (k n))) ∧
        Q.ConcreteOrderedIdentification (fun n=>hratio (j (k n))) ∧
        ∀(l:ℕ→ℕ) (hl:StrictMono l),
          (Q.subsequence hconn (hpt.comp (hj.comp hk).tendsto_atTop)
            (hqt.comp (hj.comp hk).tendsto_atTop) hk₀ (fun n=>hratio (j (k n))) l hl).OrderedIdentification
              (fun n=>hratio (j (k (l n)))) := by
  obtain ⟨M,hM⟩:=eventually_atTop.mp
    (((hpt.comp hj.tendsto_atTop).eventually_gt_atTop 1).and
      ((hqt.comp hj.tendsto_atTop).eventually_gt_atTop 1))
  let j₀:ℕ→ℕ:=fun n=>j (n+M)
  have hj₀:StrictMono j₀:=fun a b hab=>hj (Nat.add_lt_add_right hab M)
  obtain ⟨κ,hκI,l,hl,hκt⟩:=(isCompact_Icc:IsCompact (Icc k₀ k₁)).tendsto_subseq'
    (Eventually.of_forall (fun n=>hratio (j₀ n))).frequently
  obtain ⟨k,hk,hp₀,hq₀,⟨Q⟩⟩:=proposition_5_16_original D hg hconn p q hpt hqt Z
    hk₀ hratio hB (j₀∘l) (hj₀.comp hl)
  let K:ℕ→ℕ:=fun n=>l (k n)+M
  have hK:StrictMono K:=fun a b hab=>Nat.add_lt_add_right ((hl.comp hk) hab) M
  have hp:∀n,1<p (j (K n)):=fun n=>(hM (l (k n)+M) (Nat.le_add_left _ _)).1
  have hq:∀n,1<q (j (K n)):=fun n=>(hM (l (k n)+M) (Nat.le_add_left _ _)).2
  have hptK:=hpt.comp (hj.comp hK).tendsto_atTop
  have hqtK:=hqt.comp (hj.comp hK).tendsto_atTop
  have hrK:∀n,q (j (K n))/p (j (K n))∈Icc k₀ k₁:=fun n=>hratio (j (K n))
  have hκK:Tendsto (fun n=>q (j (K n))/p (j (K n))) atTop (𝓝 κ):=
    hκt.comp hk.tendsto_atTop
  have Q':QuantizedFiniteCores D hg (fun n=>p (j (K n))) (fun n=>q (j (K n)))
      (fun n=>zero_lt_one.trans (hp n)) (fun n=>zero_lt_one.trans (hq n))
      (fun n=>Z (j (K n))) k₀ k₁:=Q
  refine ⟨K,hK,hp,hq,κ,hκI,hκK,Q',?_,?_,?_,?_⟩
  · exact Q'.log_energy_correction_original hconn hp hq hptK hqtK hk₀ hrK hκK
  · exact Q'.ordered_identification hconn hp hq hptK hqtK hk₀ hrK hκK hholder hα hα1
  · exact Q'.concrete_ordered_identification hconn hp hq hptK hqtK hk₀ hrK hκK hholder hα hα1
  · intro t ht
    exact (Q'.subsequence hconn hptK hqtK hk₀ hrK t ht).ordered_identification hconn
      (fun n=>hp (t n)) (fun n=>hq (t n)) (hptK.comp ht.tendsto_atTop)
      (hqtK.comp ht.tendsto_atTop) hk₀ (fun n=>hrK (t n))
      (hκK.comp ht.tendsto_atTop) hholder hα hα1

/-- The nondegenerate clause uses the already selected physical branch,
and is uniform over arbitrary exponent paths in the fixed ratio interval. -/
theorem theorem_1_5_nondegenerate {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} [NeZero N] {k₀ k₁:ℝ} {a:Fin N→Plane}
    (F:BranchSeparation.SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) (hk₀:0<k₀) : F.identifies :=
  selected_physical_branch_identifies F hholder hα hα1 hconn hk₀

end PlanarArxiv.Multicore
