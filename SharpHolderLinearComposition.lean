import SharpHolderMultiplication

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped NNReal ENNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

variable {X Y F G : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α K : ℝ≥0}

private theorem holderPrecomp_gauge {φ : X → Y} (hφ : LipschitzWith K φ)
    (f : BoundedHolderSpace (X:=Y) (F:=F) α) :
    eHolderGauge α (fun x=>f (φ x))≤
      (((1+K^(α:ℝ))*‖f‖₊:ℝ≥0):ℝ≥0∞) := by
  have hh : HolderWith (‖f‖₊*K^(α:ℝ)) α (fun x=>f (φ x)) := by
    simpa only [mul_one,Function.comp_def] using
      (boundedHolderSpace_holderWith f).comp hφ.holderWith
  have hs : eSupNormOn univ (fun x=>f (φ x))≤(‖f‖₊:ℝ≥0∞) := by
    rw [eSupNormOn_le]
    intro x _
    convert! ENNReal.ofReal_le_ofReal (norm_boundedHolderSpace_apply_le f (φ x)) using 1
    simp only [←coe_nnnorm f,ENNReal.ofReal_coe_nnreal]
  unfold eHolderGauge
  calc
    _≤(‖f‖₊:ℝ≥0∞)+((‖f‖₊*K^(α:ℝ):ℝ≥0):ℝ≥0∞) :=
      add_le_add hs hh.eHolderNorm_le
    _=(((1+K^(α:ℝ))*‖f‖₊:ℝ≥0):ℝ≥0∞) := by
      simp only [ENNReal.coe_mul,ENNReal.coe_add,ENNReal.coe_one]
      ring

def holderPrecomposition {φ : X → Y} (hφ : LipschitzWith K φ) :
    BoundedHolderSpace (X:=Y) (F:=F) α →L[ℝ]
      BoundedHolderSpace (X:=X) (F:=F) α :=
  (show BoundedHolderSpace (X:=Y) (F:=F) α →ₗ[ℝ]
      BoundedHolderSpace (X:=X) (F:=F) α from
    { toFun f := ⟨fun x=>f (φ x),ne_top_of_le_ne_top ENNReal.coe_ne_top (holderPrecomp_gauge hφ f)⟩
      map_add' f g := by apply boundedHolderSpace_ext; intro x; rfl
      map_smul' a f := by apply boundedHolderSpace_ext; intro x; rfl }).mkContinuous
        ((1+K^(α:ℝ):ℝ≥0):ℝ) (by
          intro f
          change (eHolderGauge α (fun x=>f (φ x))).toReal≤_
          have h := ENNReal.toReal_mono ENNReal.coe_ne_top (holderPrecomp_gauge hφ f)
          simpa only [ENNReal.coe_toReal,NNReal.coe_mul,coe_nnnorm] using h)

@[simp] theorem holderPrecomposition_apply {φ : X → Y} (hφ : LipschitzWith K φ)
    (f : BoundedHolderSpace (X:=Y) (F:=F) α) (x : X) :
    holderPrecomposition hφ f x=f (φ x) := rfl

theorem holderPrecomposition_norm_le {φ : X → Y} (hφ : LipschitzWith K φ) :
    ‖holderPrecomposition (F:=F) (α:=α) hφ‖≤((1+K^(α:ℝ):ℝ≥0):ℝ) := by
  apply (holderPrecomposition hφ).opNorm_le_bound (NNReal.coe_nonneg _)
  intro f
  change (eHolderGauge α (fun x=>f (φ x))).toReal≤_
  have h := ENNReal.toReal_mono ENNReal.coe_ne_top (holderPrecomp_gauge hφ f)
  simpa only [ENNReal.coe_toReal,NNReal.coe_mul,coe_nnnorm] using h

private theorem holderPostcomp_gauge (L : F →L[ℝ] G)
    (f : BoundedHolderSpace (X:=X) (F:=F) α) :
    eHolderGauge α (fun x=>L (f x))≤((2*‖L‖₊*‖f‖₊:ℝ≥0):ℝ≥0∞) := by
  have hh : HolderWith (‖L‖₊*‖f‖₊) α (fun x=>L (f x)) := by
    simpa only [NNReal.coe_one,NNReal.rpow_one,one_mul,Function.comp_def] using
      L.lipschitz.holderWith.comp (boundedHolderSpace_holderWith f)
  have hs : eSupNormOn univ (fun x=>L (f x))≤((‖L‖₊*‖f‖₊:ℝ≥0):ℝ≥0∞) := by
    rw [eSupNormOn_le]
    intro x _
    have hn := (L.le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_left (norm_boundedHolderSpace_apply_le f x) (norm_nonneg L))
    convert! ENNReal.ofReal_le_ofReal hn using 1
    exact ENNReal.ofReal_coe_nnreal.symm
  unfold eHolderGauge
  calc
    _≤((‖L‖₊*‖f‖₊:ℝ≥0):ℝ≥0∞)+((‖L‖₊*‖f‖₊:ℝ≥0):ℝ≥0∞) :=
      add_le_add hs hh.eHolderNorm_le
    _=((2*‖L‖₊*‖f‖₊:ℝ≥0):ℝ≥0∞) := by
      simp only [ENNReal.coe_mul,ENNReal.coe_ofNat]
      ring

def holderPostcomposition (L : F →L[ℝ] G) :
    BoundedHolderSpace (X:=X) (F:=F) α →L[ℝ]
      BoundedHolderSpace (X:=X) (F:=G) α :=
  (show BoundedHolderSpace (X:=X) (F:=F) α →ₗ[ℝ]
      BoundedHolderSpace (X:=X) (F:=G) α from
    { toFun f := ⟨fun x=>L (f x),ne_top_of_le_ne_top ENNReal.coe_ne_top (holderPostcomp_gauge L f)⟩
      map_add' f g := by apply boundedHolderSpace_ext; intro x; exact L.map_add _ _
      map_smul' a f := by apply boundedHolderSpace_ext; intro x; exact L.map_smul a (f x) }).mkContinuous
        (2*‖L‖) (by
          intro f
          change (eHolderGauge α (fun x=>L (f x))).toReal≤_
          have h := ENNReal.toReal_mono ENNReal.coe_ne_top (holderPostcomp_gauge L f)
          simpa only [ENNReal.coe_toReal,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm] using h)

@[simp] theorem holderPostcomposition_apply (L : F →L[ℝ] G)
    (f : BoundedHolderSpace (X:=X) (F:=F) α) (x : X) :
    holderPostcomposition L f x=L (f x) := rfl

theorem holderPostcomposition_norm_le (L : F →L[ℝ] G) :
    ‖holderPostcomposition (X:=X) (α:=α) L‖≤2*‖L‖ := by
  apply (holderPostcomposition L).opNorm_le_bound (by positivity)
  intro f
  change (eHolderGauge α (fun x=>L (f x))).toReal≤_
  have h := ENNReal.toReal_mono ENNReal.coe_ne_top (holderPostcomp_gauge L f)
  simpa only [ENNReal.coe_toReal,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm] using h

end RadialPower.SharpSchauder
