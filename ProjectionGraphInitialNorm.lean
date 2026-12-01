import ProjectionGraphH01Preservation
import ProjectionSobolevNorm
import ProjectionCompactMultiplierNorm
import ProjectionTangentialGlobalDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

open RadialPower.ProjectionBoundaryRegularity

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Exact L2 transport through the measure-preserving graph chart. -/
theorem graph_pullback_l2Size_eq
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    l2Size (euclideanGraphLift χ ⁻¹' Ω) (f ∘ euclideanGraphLift χ) =
      l2Size Ω f := by
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving (p := 2) hf.aestronglyMeasurable
      (euclideanGraphLift_restrict_measurePreserving hχ hΩ.measurableSet))

/-- Norm transport for arbitrary actual witnesses of the original H01 datum
and its graph pullback. The gradient formula is supplied by the canonical
H01 pullback construction and transferred by weak-derivative uniqueness. -/
theorem h01_graph_pullback_w12Size_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t : ℝ, |deriv χ t| ≤ K)
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    {u : Plane → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (hw : DeGiorgi.MemW1pWitness 2 u Ω)
    (hv : DeGiorgi.MemW1pWitness 2
      (u ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω)) :
    w12Size hv ≤ (K + 3) * w12Size hw := by
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous
  obtain ⟨hw₀, hv₀, hgrad⟩ :=
    h01_graph_pullback_exists_witness hΩ hχ
      (K := K) (fun x _ => hbound (x 0)) hu
  have hmp :=
    euclideanGraphLift_restrict_measurePreserving hχ hΩ.measurableSet
  have hg₀ :
      MemLp (fun x => hw₀.weakGrad (euclideanGraphLift χ x) 0)
        2 (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)) :=
    (hw₀.weakGrad_component_memLp 0).comp_measurePreserving hmp
  have hg₁ :
      MemLp (fun x => hw₀.weakGrad (euclideanGraphLift χ x) 1)
        2 (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)) :=
    (hw₀.weakGrad_component_memLp 1).comp_measurePreserving hmp
  have hc : Continuous (fun x : Plane => deriv χ (x 0)) :=
    (hχ.continuous_deriv (by simp)).comp (by fun_prop)
  obtain ⟨hprod, hprod_size⟩ :=
    continuous_multiplier_memLp_l2Size_le hc hK
      (fun x => hbound (x 0)) hg₁
  have hcomponent₀ :
      (fun x => hv₀.weakGrad x 0) =
        (fun x => hw₀.weakGrad (euclideanGraphLift χ x) 0 +
          deriv χ (x 0) * hw₀.weakGrad (euclideanGraphLift χ x) 1) := by
    funext x
    exact (congrArg (fun g : Plane => g 0) (hgrad x)).trans
      (euclideanPullbackGradient_components χ hw₀.weakGrad x).1
  have hcomponent₁ :
      (fun x => hv₀.weakGrad x 1) =
        (fun x => hw₀.weakGrad (euclideanGraphLift χ x) 1) := by
    funext x
    exact (congrArg (fun g : Plane => g 1) (hgrad x)).trans
      (euclideanPullbackGradient_components χ hw₀.weakGrad x).2
  have hvalue :=
    graph_pullback_l2Size_eq hχ hΩ hw₀.memLp
  have hsize₀ :=
    graph_pullback_l2Size_eq hχ hΩ (hw₀.weakGrad_component_memLp 0)
  have hsize₁ :=
    graph_pullback_l2Size_eq hχ hΩ (hw₀.weakGrad_component_memLp 1)
  have hpartial₀ :
      l2Size (euclideanGraphLift χ ⁻¹' Ω) (fun x => hv₀.weakGrad x 0) ≤
        l2Size Ω (fun x => hw₀.weakGrad x 0) +
          K * l2Size Ω (fun x => hw₀.weakGrad x 1) := by
    rw [hcomponent₀]
    have htriangle := l2Size_add_le hg₀ hprod
    change
      l2Size (euclideanGraphLift χ ⁻¹' Ω)
          (fun x => hw₀.weakGrad (euclideanGraphLift χ x) 0) =
        l2Size Ω (fun x => hw₀.weakGrad x 0) at hsize₀
    change
      l2Size (euclideanGraphLift χ ⁻¹' Ω)
          (fun x => hw₀.weakGrad (euclideanGraphLift χ x) 1) =
        l2Size Ω (fun x => hw₀.weakGrad x 1) at hsize₁
    rw [hsize₀] at htriangle
    rw [hsize₁] at hprod_size
    exact htriangle.trans (add_le_add le_rfl hprod_size)
  have hpartial₁ :
      l2Size (euclideanGraphLift χ ⁻¹' Ω) (fun x => hv₀.weakGrad x 1) =
        l2Size Ω (fun x => hw₀.weakGrad x 1) := by
    rw [hcomponent₁]
    exact hsize₁
  have hcanonical : w12Size hv₀ ≤ (K + 3) * w12Size hw₀ := by
    have hu₀ := l2Size_nonneg Ω u
    have hg₀n := l2Size_nonneg Ω (fun x => hw₀.weakGrad x 0)
    have hg₁n := l2Size_nonneg Ω (fun x => hw₀.weakGrad x 1)
    unfold w12Size
    simp only [Fin.sum_univ_two]
    rw [hvalue, hpartial₁]
    nlinarith [mul_nonneg hK hu₀, mul_nonneg hK hg₀n]
  rw [w12Size_witness_eq hS hv hv₀, w12Size_witness_eq hΩ hw hw₀]
  exact hcanonical

/-- Zero extension preserves each actual L2 component exactly. -/
theorem zero_extension_l2Size_eq
    {Ω : Set Plane} (hΩ : IsOpen Ω) (f : Plane → ℝ) :
    l2Size (univ : Set Plane) (Ω.indicator f) = l2Size Ω f := by
  unfold l2Size
  rw [Measure.restrict_univ,
    eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet]

/-- The genuine H01 zero-extension witness preserves the full W12 size. -/
theorem zeroExtendedWitness_w12Size_eq
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    {u : Plane → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    w12Size (zeroExtendedWitness hΩ hu w) = w12Size w := by
  unfold w12Size
  rw [zero_extension_l2Size_eq hΩ u]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hcomponent :
      (fun x => (zeroExtendedWitness hΩ hu w).weakGrad x i) =
        Ω.indicator (fun x => w.weakGrad x i) := by
    funext x
    exact zeroExtendedWitness_component hΩ hu w x i
  rw [hcomponent]
  exact zero_extension_l2Size_eq hΩ _

/-- Restriction decreases L2 size; finiteness of the upper norm justifies
passing from ENNReal to real numbers. -/
theorem l2Size_restrict_le
    {Ω T : Set Plane} (hsub : T ⊆ Ω)
    {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    l2Size T f ≤ l2Size Ω f := by
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl))

/-- The actual restricted witness retains its weak gradient and has no
larger W12 size. -/
theorem restrictWitness_w12Size_le
    {Ω T : Set Plane} (hT : IsOpen T) (hsub : T ⊆ Ω)
    {u : Plane → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    w12Size (DeGiorgi.MemW1pWitness.restrict hT hsub w) ≤
      w12Size w := by
  unfold w12Size
  apply add_le_add
  · exact l2Size_restrict_le hsub w.memLp
  · apply Finset.sum_le_sum
    intro i _
    exact l2Size_restrict_le hsub (w.weakGrad_component_memLp i)

/-- Any actual witness on an open subdomain obeys the restriction bound. -/
theorem w12Size_restrict_le
    {Ω T : Set Plane} (hT : IsOpen T) (hsub : T ⊆ Ω)
    {u : Plane → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (v : DeGiorgi.MemW1pWitness 2 u T) :
    w12Size v ≤ w12Size w := by
  rw [w12Size_witness_eq hT v
    (DeGiorgi.MemW1pWitness.restrict hT hsub w)]
  exact restrictWitness_w12Size_le hT hsub w

/-- Fixed compact C1 chart and multiplier give a constant chosen before
the domains and the initial H01 datum. The constructed witness is an actual
weak-derivative witness on the arbitrary open target domain. -/
theorem compact_graph_initial_uniform_w12Size_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    {η : Plane → ℝ} (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω T : Set Plane) (_hΩ : IsOpen Ω) (_hT : IsOpen T)
        (u : Plane → ℝ) (_hu : DeGiorgi.MemH01 u Ω)
        (hw : DeGiorgi.MemW1pWitness 2 u Ω),
        ∃ wv : DeGiorgi.MemW1pWitness 2
          (fun x => η x *
            (euclideanGraphLift χ ⁻¹' Ω).indicator
              (u ∘ euclideanGraphLift χ) x) T,
          w12Size wv ≤ C * w12Size hw := by
  obtain ⟨K₀, hK₀⟩ :=
    (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support hcχ.deriv
  let K : ℝ := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hbound : ∀ t : ℝ, |deriv χ t| ≤ K := by
    intro t
    have ht : |deriv χ t| ≤ K₀ := by
      simpa only [Real.norm_eq_abs] using hK₀ t
    exact ht.trans (le_max_left _ _)
  obtain ⟨M, hM, hmult⟩ :=
    compactC1MultiplyWitness_uniform_w12Size_le hη hcη
  refine ⟨M * (K + 3), mul_pos hM (by linarith), ?_⟩
  intro Ω T hΩ hT u hu hw
  let S : Set Plane := euclideanGraphLift χ ⁻¹' Ω
  have hS : IsOpen S :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous
  have hpull : DeGiorgi.MemH01 (u ∘ euclideanGraphLift χ) S :=
    h01_graph_pullback_memH01 hΩ hχ
      (K := K) (fun x _ => hbound (x 0)) hu
  obtain ⟨_hw₀, hv, _hgrad⟩ :=
    h01_graph_pullback_exists_witness hΩ hχ
      (K := K) (fun x _ => hbound (x 0)) hu
  let wz := zeroExtendedWitness hS hpull hv
  let wm := compactC1MultiplyWitness isOpen_univ wz hη hcη
  let wv := DeGiorgi.MemW1pWitness.restrict hT (subset_univ T) wm
  refine ⟨wv, ?_⟩
  have hrestrict : w12Size wv ≤ w12Size wm :=
    restrictWitness_w12Size_le hT (subset_univ T) wm
  have hmul : w12Size wm ≤ M * w12Size wz :=
    hmult univ isOpen_univ _ wz
  have hzero : w12Size wz = w12Size hv :=
    zeroExtendedWitness_w12Size_eq hS hpull hv
  have hgraph : w12Size hv ≤ (K + 3) * w12Size hw :=
    h01_graph_pullback_w12Size_le hχ hK hbound hΩ hu hw hv
  calc
    w12Size wv ≤ w12Size wm := hrestrict
    _ ≤ M * w12Size wz := hmul
    _ = M * w12Size hv := by rw [hzero]
    _ ≤ M * ((K + 3) * w12Size hw) :=
      mul_le_mul_of_nonneg_left hgraph hM.le
    _ = (M * (K + 3)) * w12Size hw := by ring

end RadialPower.ProjectionBoundaryGeometry
