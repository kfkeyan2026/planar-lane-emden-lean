import LinearHigherFiniteCover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine finite Lp norms glue quantitatively, with overlap allowed.
All norms on the right are proved finite before applying toReal. -/
theorem eLpNorm_toReal_finite_open_cover {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hcover : Ω ⊆ ⋃ i, U i) {f : E → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p (volume.restrict Ω)) :
    (eLpNorm f p (volume.restrict Ω)).toReal ≤
      ∑ i, (eLpNorm f p (volume.restrict (Ω ∩ U i))).toReal := by
  classical
  let g : ι → E → ℝ := fun i => (U i).indicator (fun x => ‖f x‖)
  have hg : ∀ i, MemLp (g i) p (volume.restrict Ω) :=
    fun i => hf.norm.indicator (hU i).measurableSet
  have hpoint : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ ‖(∑ i,g i) x‖ := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
    have hnon : ∀ j, 0 ≤ g j x := fun j => by
      by_cases hj : x ∈ U j <;> simp [g,hj]
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg (fun j _ => hnon j))]
    have hh := Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
    simpa [g,hi] using hh
  have hb : eLpNorm f p (volume.restrict Ω) ≤ ∑ i,eLpNorm (g i) p (volume.restrict Ω) :=
    (eLpNorm_mono_ae hpoint).trans (eLpNorm_sum_le (fun i _ => (hg i).aestronglyMeasurable) hp)
  have hn : ∀ i ∈ (Finset.univ : Finset ι),eLpNorm (g i) p (volume.restrict Ω) ≠ ⊤ :=
    fun i _ => (hg i).eLpNorm_ne_top
  have hh := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hn) hb
  rw [ENNReal.toReal_sum hn] at hh
  convert! hh using 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp [g]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hU i).measurableSet,
    Measure.restrict_restrict (hU i).measurableSet,inter_comm]
  change (eLpNorm f p (volume.restrict (U i ∩ Ω))).toReal =
    (eLpNorm (fun x => ‖f x‖) p (volume.restrict (U i ∩ Ω))).toReal
  rw [eLpNorm_norm]

def firstWeakLpSize {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (w : DeGiorgi.MemW1pWitness p u Ω) : ℝ :=
  (eLpNorm u p (volume.restrict Ω)).toReal +
    ∑ i : Fin 2,(eLpNorm (fun x => w.weakGrad x i) p (volume.restrict Ω)).toReal

def secondWeakLpSize {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E}
    (w : DeGiorgi.MemW1pWitness p u Ω)
    (wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness p (fun x => w.weakGrad x i) Ω) : ℝ :=
  firstWeakLpSize w + ∑ i : Fin 2,firstWeakLpSize (wd i)

theorem firstWeakLpSize_finite_open_cover {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (U : ι → Set E) (hU : ∀ i,IsOpen (U i))
    (hcover : Ω ⊆ ⋃ i,U i) {u : E → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (w : DeGiorgi.MemW1pWitness p u Ω) :
    firstWeakLpSize w ≤ ∑ i,firstWeakLpSize (w.restrict (hΩ.inter (hU i)) inter_subset_left) := by
  have hv := eLpNorm_toReal_finite_open_cover hΩ U hU hcover hp w.memLp
  have hd := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) =>
    eLpNorm_toReal_finite_open_cover hΩ U hU hcover hp (w.weakGrad_component_memLp j))
  rw [Finset.sum_comm] at hd
  simpa only [firstWeakLpSize,DeGiorgi.MemW1pWitness.restrict,Finset.sum_add_distrib] using add_le_add hv hd

theorem secondWeakLpSize_finite_open_cover {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (U : ι → Set E) (hU : ∀ i,IsOpen (U i))
    (hcover : Ω ⊆ ⋃ i,U i) {u : E → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (w : DeGiorgi.MemW1pWitness p u Ω)
    (wd : ∀ j : Fin 2,DeGiorgi.MemW1pWitness p (fun x => w.weakGrad x j) Ω) :
    secondWeakLpSize w wd ≤ ∑ i,secondWeakLpSize
      (w.restrict (hΩ.inter (hU i)) inter_subset_left)
      (fun j => (wd j).restrict (hΩ.inter (hU i)) inter_subset_left) := by
  have hv := firstWeakLpSize_finite_open_cover hΩ U hU hcover hp w
  have hd := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) =>
    firstWeakLpSize_finite_open_cover hΩ U hU hcover hp (wd j))
  rw [Finset.sum_comm] at hd
  simpa only [secondWeakLpSize,Finset.sum_add_distrib] using add_le_add hv hd

end RadialPower.ProjectedLinear
