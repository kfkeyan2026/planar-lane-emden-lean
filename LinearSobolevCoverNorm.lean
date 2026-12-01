import LinearSobolevCompactCover
import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The global actual L2 norm is controlled by the sum of local norms over a
finite measurable cover. Overlap is allowed; no partition derivative enters. -/
theorem l2Size_finite_open_cover {ι:Type*} [Fintype ι]
    {Ω:Set E} (hΩ:IsOpen Ω) (U:ι→Set E) (hU:∀i,IsOpen (U i))
    (hcover:Ω⊆⋃i,U i) {f:E→ℝ} (hf:MemLp f 2 (volume.restrict Ω)) :
    l2Size Ω f ≤ ∑i,l2Size (Ω∩U i) f := by
  classical
  let g:ι→E→ℝ:=fun i=>(U i).indicator (fun x=>‖f x‖)
  have hg:∀i,MemLp (g i) 2 (volume.restrict Ω):=
    fun i=>hf.norm.indicator (hU i).measurableSet
  have hpoint:∀ᵐx∂volume.restrict Ω,‖f x‖ ≤ ‖(∑i,g i) x‖ := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover hx)
    have hnon:∀j,0 ≤ g j x:=fun j=>by
      by_cases hj:x∈U j <;> simp [g,hj]
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg (fun j _=>hnon j))]
    have hh:=Finset.single_le_sum (fun j _=>hnon j) (Finset.mem_univ i)
    simpa [g,hi] using hh
  have hb:(eLpNorm f 2 (volume.restrict Ω)) ≤ ∑i,eLpNorm (g i) 2 (volume.restrict Ω):=
    (eLpNorm_mono_ae hpoint).trans (eLpNorm_sum_le (fun i _=>(hg i).aestronglyMeasurable) (by norm_num))
  have hn:∀i∈(Finset.univ:Finset ι),eLpNorm (g i) 2 (volume.restrict Ω)≠⊤:=
    fun i _=>(hg i).eLpNorm_ne_top
  have hh:=ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hn) hb
  rw [ENNReal.toReal_sum hn] at hh
  convert! hh using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold l2Size
  dsimp [g]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hU i).measurableSet,
    Measure.restrict_restrict (hU i).measurableSet]
  change (eLpNorm f 2 (volume.restrict (Ω∩U i))).toReal=
    (eLpNorm (fun x=>‖f x‖) 2 (volume.restrict (U i∩Ω))).toReal
  rw [inter_comm,eLpNorm_norm]

theorem w12Size_finite_open_cover {ι:Type*} [Fintype ι]
    {Ω:Set E} (hΩ:IsOpen Ω) (U:ι→Set E) (hU:∀i,IsOpen (U i))
    (hcover:Ω⊆⋃i,U i) {f:E→ℝ} (w:DeGiorgi.MemW1pWitness 2 f Ω) :
    w12Size w ≤ ∑i,w12Size (w.restrict (hΩ.inter (hU i)) inter_subset_left) := by
  have hv:=l2Size_finite_open_cover hΩ U hU hcover w.memLp
  have hd:=Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 2)))=>
    l2Size_finite_open_cover hΩ U hU hcover (w.weakGrad_component_memLp j))
  rw [Finset.sum_comm] at hd
  have hh:=add_le_add hv hd
  simpa only [w12Size,DeGiorgi.MemW1pWitness.restrict,Finset.sum_add_distrib] using hh

theorem w22Size_finite_open_cover {ι:Type*} [Fintype ι]
    {Ω:Set E} (hΩ:IsOpen Ω) (U:ι→Set E) (hU:∀i,IsOpen (U i))
    (hcover:Ω⊆⋃i,U i) {f:E→ℝ} (w:DeGiorgi.MemW1pWitness 2 f Ω)
    (wd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x j) Ω) :
    w22Size w wd ≤ ∑i,w22Size (w.restrict (hΩ.inter (hU i)) inter_subset_left)
      (fun j=>(wd j).restrict (hΩ.inter (hU i)) inter_subset_left) := by
  have hv:=w12Size_finite_open_cover hΩ U hU hcover w
  have hd:=Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 2)))=>
    w12Size_finite_open_cover hΩ U hU hcover (wd j))
  rw [Finset.sum_comm] at hd
  have hh:=add_le_add hv hd
  simpa only [w22Size,Finset.sum_add_distrib] using hh

end RadialPower.ProjectionBoundaryRegularity
