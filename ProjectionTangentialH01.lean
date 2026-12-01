import ProjectionWeakDifferenceConvergence
import ProjectionTangentialDifferenceWitness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine gradient difference estimate forces the true tangential weak
derivative to have zero trace. Global zero-extension derivatives, strong L2
quotient convergence, and actual H01 strong closure supply the proof. -/
theorem tangential_memH01_of_difference_gradient_bound {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (i : Fin 2) (hΩa : ∀ h : ℝ, ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ h : ℝ, h ≠ 0 →
      l2Size Ω (fieldDifference (h • EuclideanSpace.single i 1) h w.weakGrad) ≤ M) :
    DeGiorgi.MemH01 (fun x => w.weakGrad x i) Ω := by
  obtain ⟨G,hG⟩ := tangential_global_gradient_of_difference_bound hΩ hu w i hΩa hM hbound
  let wt : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω := {
    memLp := w.weakGrad_component_memLp i
    weakGrad := fun x => WithLp.toLp 2 (fun j => G j x)
    weakGrad_component_memLp := fun j => (hG j).1.restrict Ω
    isWeakGrad := fun j => (hG j).2.2.2 }
  let hseq : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hseq0 (n : ℕ) : hseq n ≠ 0 := by dsimp [hseq]; positivity
  have hseqt : Tendsto hseq atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),.of_forall hseq0⟩
  let fn : ℕ → E → ℝ := fun n => differenceQuotient i (hseq n) u
  let wfn (n : ℕ) := scalarDifferenceWitness i (hseq n) (hΩa (hseq n)) w
  have hfn (n : ℕ) : DeGiorgi.MemH01 (fn n) Ω := by
    exact memW01p_difference_quotient (hΩa (hseq n)) hu (hseq n)
  have hzero : DeGiorgi.HasWeakPartialDeriv i (Ω.indicator (fun x => w.weakGrad x i))
      (Ω.indicator u) univ := by
    simpa only [zeroExtendedWitness_component] using (zeroExtendedWitness hΩ hu w).isWeakGrad i
  have hu0 : MemLp (Ω.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr w.memLp
  have hgi0 : MemLp (Ω.indicator (fun x => w.weakGrad x i)) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (w.weakGrad_component_memLp i)
  have hfun := (weakPartial_difference_tendsto hu0 hgi0 hzero).comp hseqt
  apply ProjectionBoundaryGeometry.memH01_of_l2_witness_limit hΩ wt hfn wfn
  · apply hfun.congr'
    exact .of_forall fun n => (difference_error_indicator_norm hΩ.measurableSet i
      (hseq n) (hΩa (hseq n)) u (fun x => w.weakGrad x i)).symm
  · intro j
    have hgj0 : MemLp (Ω.indicator (fun x => w.weakGrad x j)) 2 volume :=
      (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (w.weakGrad_component_memLp j)
    have hlim := (weakPartial_difference_tendsto hgj0 (hG j).1 (hG j).2.1).comp hseqt
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    intro n
    have hb := difference_error_restrict_le_global hΩ.measurableSet i (hseq n) (hΩa (hseq n))
      (fun x => w.weakGrad x j) (G j)
    convert! hb using 1
    simp only [wfn,wt,scalarDifferenceWitness_component]

/-- The actual scalar weak PDE proves the required gradient estimate, so the
zero-trace tangential derivative conclusion has no quotient-bound hypothesis. -/
theorem poisson_tangential_memH01 {Ω : Set E} (hΩ : IsOpen Ω)
    {A : E → (E →L[ℝ] E)} {K : ℝ≥0} (hA : LipschitzWith K A)
    {M lam : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ x∈Ω, ∀ v : E, lam*‖v‖^2 ≤ ⟪A x v,v⟫_ℝ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) {g : E → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω))
    (heq : ∀ (φ : E → ℝ), DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) = ∫ x in Ω, g x*φ x)
    (i : Fin 2)
    (hΩa : ∀ h : ℝ, ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω) :
    DeGiorgi.MemH01 (fun x => w.weakGrad x i) Ω := by
  apply tangential_memH01_of_difference_gradient_bound hΩ hu w i hΩa
    (M := ((K : ℝ)*l2Size Ω w.weakGrad+l2Size Ω g)/lam)
  · exact div_nonneg (add_nonneg (mul_nonneg K.coe_nonneg (l2Size_nonneg _ _))
      (l2Size_nonneg _ _)) hlam.le
  · exact poisson_uniform_difference_gradient_bound hΩ hA hM hlam hell hu w hg heq i hΩa

end RadialPower.ProjectionBoundaryRegularity



