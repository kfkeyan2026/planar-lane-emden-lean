import ProjectionHalfPlaneH2Embedding
import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem halfPlane_ae_compact_W12_norm_uniform {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane),
      f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f →
      (eLpNorm f (ENNReal.ofReal (2*p/(2-p))) (volume.restrict UpperHalfPlane)).toReal ≤
        C*w12Size w := by
  have hp0 : 0 < p := by linarith
  have he : 0 ≤ 1/p-1/2 := sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hp0 hp2.le)
  have hm : (volume.restrict UpperHalfPlane) K ≠ ⊤ :=
    ne_of_lt ((Measure.restrict_apply_le UpperHalfPlane K).trans_lt hK.measure_lt_top)
  let B : ℝ≥0∞ := ENNReal.ofReal (DeGiorgi.CGns 2 p)*2*
    ((volume.restrict UpperHalfPlane) K)^(1/p-1/2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg he hm)
  refine ⟨B.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f w hs
  have hb := halfPlane_ae_compact_W12_eLpNorm_le hp hp2 hK w hs
  have hbound : eLpNorm f (ENNReal.ofReal (2*p/(2-p))) (volume.restrict UpperHalfPlane) ≤
      B*(eLpNorm (fun x => w.weakGrad x 0) 2 (volume.restrict UpperHalfPlane)+
        eLpNorm (fun x => w.weakGrad x 1) 2 (volume.restrict UpperHalfPlane)) := by
    convert hb using 1
    dsimp [B]
    ring
  have hsum : eLpNorm (fun x => w.weakGrad x 0) 2 (volume.restrict UpperHalfPlane)+
      eLpNorm (fun x => w.weakGrad x 1) 2 (volume.restrict UpperHalfPlane) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(w.weakGrad_component_memLp 0).eLpNorm_ne_top,
      (w.weakGrad_component_memLp 1).eLpNorm_ne_top⟩
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hB hsum) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_add
    (w.weakGrad_component_memLp 0).eLpNorm_ne_top
    (w.weakGrad_component_memLp 1).eLpNorm_ne_top] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  change l2Size UpperHalfPlane (fun x => w.weakGrad x 0)+
    l2Size UpperHalfPlane (fun x => w.weakGrad x 1) ≤ _
  simp only [w12Size,Fin.sum_univ_two]
  exact le_add_of_nonneg_left (l2Size_nonneg _ _)

theorem gradient_norm_toReal_le_components {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ : Measure E} {G : E → E} (hG : ∀ i : Fin 2, MemLp (fun x => G x i) p μ) :
    (eLpNorm G p μ).toReal ≤ (eLpNorm (fun x => G x 0) p μ).toReal+
      (eLpNorm (fun x => G x 1) p μ).toReal := by
  have hb : eLpNorm G p μ ≤ eLpNorm (fun x => G x 0) p μ+
      eLpNorm (fun x => G x 1) p μ := by
    calc
      _ ≤ eLpNorm (fun x => ‖G x 0‖+‖G x 1‖) p μ := by
        apply eLpNorm_mono
        intro x
        change ‖G x‖ ≤ |‖G x 0‖+‖G x 1‖|
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact euclidean_norm_le_coordinate_norms (G x)
      _ ≤ eLpNorm (fun x => ‖G x 0‖) p μ+eLpNorm (fun x => ‖G x 1‖) p μ :=
        eLpNorm_add_le (hG 0).aestronglyMeasurable.norm (hG 1).aestronglyMeasurable.norm hp
      _ = _ := by rw [eLpNorm_norm,eLpNorm_norm]
  have hfin := ENNReal.add_ne_top.mpr ⟨(hG 0).eLpNorm_ne_top,(hG 1).eLpNorm_ne_top⟩
  simpa only [ENNReal.toReal_add (hG 0).eLpNorm_ne_top (hG 1).eLpNorm_ne_top] using
    ENNReal.toReal_mono hfin hb

/-- A uniform W1q norm bound in the true W22 size, with compact support fixed
before all functions and all actual derivative witnesses. -/
theorem halfPlane_ae_compactH2_norm_uniform {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) UpperHalfPlane),
      f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f →
      (eLpNorm f (ENNReal.ofReal (2*p/(2-p))) (volume.restrict UpperHalfPlane)).toReal+
        (eLpNorm w.weakGrad (ENNReal.ofReal (2*p/(2-p))) (volume.restrict UpperHalfPlane)).toReal ≤
          C*w22Size w wd := by
  obtain ⟨C,hC,hbound⟩ := halfPlane_ae_compact_W12_norm_uniform hp hp2 hK
  refine ⟨C,hC,?_⟩
  intro f w wd hs
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  let wK := sobolevRepresentativeWitness w hs
  have hgi (i : Fin 2) : (fun x => w.weakGrad x i) =ᵐ[volume.restrict UpperHalfPlane]
      K.indicator (fun x => w.weakGrad x i) :=
    compactSupport_weakGrad_ae_indicator hΩ hK (fun _x hx => indicator_of_notMem hx f) wK i
  let wq := halfPlane_ae_compactH2_higherExponentWitness hp hp2 hK hs w (fun i => (wd i).memW1p)
  have hpq : 1 ≤ ENNReal.ofReal (2*p/(2-p)) := by
    apply ENNReal.one_le_ofReal.mpr
    apply (le_div_iff₀ (by linarith : 0 < 2-p)).mpr
    linarith
  have hg := gradient_norm_toReal_le_components hpq wq.weakGrad_component_memLp
  change (eLpNorm w.weakGrad _ _).toReal ≤ _ at hg
  have hd := add_le_add (hbound (wd 0) (hgi 0)) (hbound (wd 1) (hgi 1))
  have hh := add_le_add (hbound w hs) (hg.trans hd)
  exact hh.trans_eq (by simp only [w22Size,Fin.sum_univ_two]; ring)

end RadialPower.ProjectionBoundaryRegularity
