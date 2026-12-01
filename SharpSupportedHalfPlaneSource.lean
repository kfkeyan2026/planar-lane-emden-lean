import SharpLowerSourceSupport
import SharpHolderCompactExtension
import SharpHalfDiskSupportedMultiplier
import LinearGraphOddEquation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace RadialPower.SharpSchauder
open SignedGreen DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder
open ProjectedLinear ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem complexCoordinate_im (x : E) : (planeComplex x).im=x 1 := by
  change (Complex.orthonormalBasisOneI.repr.symm x).im=x 1
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

/-- A genuine Holder function on the closed half-ball, supported strictly
inside the unit ball, has a globally supported Holder extension agreeing
with the same function on the entire closed upper half-plane. -/
theorem supported_halfPlane_source_extension {α K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {f : E → ℝ}
    (hf : HolderOnWith K α f (closedBall (0:E) 2 ∩ {x : E | 0 ≤ x 1}))
    (hs : ∀ x, x ∉ closedBall (0:E) (1/2) → f x=0) :
    ∃ g : FlatHolderData α 1, ∀ x : E, 0 ≤ x 1 → g.1 (planeComplex x)=f x := by
  have hS : IsCompact (closedBall (0:E) 2 ∩ {x : E | 0 ≤ x 1}) :=
    (isCompact_closedBall (0:E) 2).inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨F,L,hFc,hFH,hFe⟩ := exists_compact_holder_extension hS hα hα1 hf
  obtain ⟨B,hB⟩ := (hFH.continuous hα).bounded_above_of_compact_support hFc
  let M : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  have hM (x : E) : ‖F x‖ ≤ M := (hB x).trans (le_max_left _ _)
  let b : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨N,J,hN,hJ⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (show ContDiff ℝ 1 (fun z : ℂ => b z) from b.contDiff) b.hasCompactSupport hα1
  have hpull : HolderWith L α (F ∘ planeComplex.symm) := by
    simpa only [NNReal.one_rpow,mul_one] using hFH.comp planeComplex.symm.isometry.lipschitz.holderWith
  have hmul : HolderWith (N*L+M*J) α (fun z : ℂ => b z*F (planeComplex.symm z)) := by
    convert! holderWith_smul_of_norm_le hJ hpull hN
      (fun z => hM (planeComplex.symm z)) using 1
  have hsup : eSupNormOn univ (fun z : ℂ => b z*F (planeComplex.symm z)) ≤
      ((N*M : ℝ≥0):ℝ≥0∞) := by
    rw [eSupNormOn_le]
    intro z _
    have hb : ‖b z*F (planeComplex.symm z)‖ ≤ (N*M:ℝ≥0) := by
      rw [norm_mul,NNReal.coe_mul]
      exact mul_le_mul (hN z) (hM _) (norm_nonneg _) N.coe_nonneg
    exact (ENNReal.ofReal_le_ofReal hb).trans_eq ENNReal.ofReal_coe_nnreal
  let g : FlatHolderData α 1 := ⟨⟨fun z => b z*F (planeComplex.symm z),by
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.coe_ne_top⟩)
      (add_le_add hsup hmul.eHolderNorm_le)⟩,by
        intro z hz
        change b z*F (planeComplex.symm z)=0
        rw [b.zero_of_le_dist (le_of_lt (not_le.mp hz)),zero_mul]⟩
  refine ⟨g,?_⟩
  intro x hx
  change b (planeComplex x)*F (planeComplex.symm (planeComplex x))=f x
  rw [planeComplex.symm_apply_apply]
  by_cases hx2 : x ∈ closedBall (0:E) 2
  · rw [hFe ⟨hx2,hx⟩]
    by_cases hxhalf : x ∈ closedBall (0:E) (1/2)
    · rw [b.one_of_mem_closedBall (by
        simpa only [mem_closedBall,dist_zero_right,planeComplex.norm_map] using hxhalf),one_mul]
    · rw [hs x hxhalf,mul_zero]
  · have hnorm : 2 < ‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hx2
    have hxhalf : x ∉ closedBall (0:E) (1/2) := by
      simpa only [mem_closedBall,dist_zero_right,not_le] using (show (1:ℝ)/2 < ‖x‖ by linarith)
    rw [b.zero_of_le_dist (by
      change (1:ℝ) ≤ dist (planeComplex x) 0
      rw [dist_zero_right,planeComplex.norm_map]
      linarith),zero_mul,hs x hxhalf]

theorem graph_lower_source_supported_extension {α K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (χ : ℝ → ℝ) (η f u : E → ℝ)
    (hηs : tsupport η ⊆ closedBall (0:E) (1/2))
    (hh : HolderOnWith K α
      (graphLowerSource χ η f u (closedBall (0:E) 2 ∩ {x : E | 0 ≤ x 1}))
      (closedBall (0:E) 2 ∩ {x : E | 0 ≤ x 1})) :
    ∃ g : FlatHolderData α 1, ∀ x : E, 0 ≤ x 1 →
      g.1 (planeComplex x)=graphLowerSource χ η f u
        (closedBall (0:E) 2 ∩ {x : E | 0 ≤ x 1}) x := by
  apply supported_halfPlane_source_extension hα hα1 hh
  intro x hx
  exact graphLowerSource_zero_outside_support χ η f u _ (fun h => hx (hηs h))

theorem oddExtension_complex_pullback (g : ℂ → ℝ) (x : E) :
    oddExtension (g ∘ planeComplex) x=oddReflection g (planeComplex x) := by
  have he : planeComplex (normalReflection x)=Complex.conjLIE (planeComplex x) := by
    change Complex.orthonormalBasisOneI.repr.symm (normalReflection x)=
      Complex.conjLIE (Complex.orthonormalBasisOneI.repr.symm x)
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,Complex.orthonormalBasisOneI_repr_symm_apply]
    apply Complex.ext <;> simp [normalReflection_apply]
  rcases lt_trichotomy (x 1) 0 with hx | hx | hx
  · rw [oddReflection_of_im_neg g (by rw [complexCoordinate_im]; exact hx)]
    simp only [oddExtension,not_lt.mpr hx.le,ite_false,hx,ite_true,Function.comp_apply,he]
  · rw [oddReflection_of_im_zero g (by rw [complexCoordinate_im]; exact hx)]
    simp [oddExtension,hx]
  · rw [oddReflection_of_im_pos g (by rw [complexCoordinate_im]; exact hx)]
    simp only [oddExtension,hx,ite_true,Function.comp_apply]

theorem oddExtension_eq_complex_source_of_ae {F : E → ℝ} {g : ℂ → ℝ}
    (he : F =ᵐ[volume.restrict ProjectionBoundaryRegularity.UpperHalfPlane] g ∘ planeComplex) :
    oddExtension F =ᵐ[volume] fun x => oddReflection g (planeComplex x) :=
  (oddExtension_congr_ae he).trans (Eventually.of_forall (oddExtension_complex_pullback g))

end RadialPower.SharpSchauder
