import SourceCentralTaylor
import SourceCentralMeasurable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem centralSource_weighted_jet_bound (d : ComplexPotentialData)
    {Γ : ℝ×ℝ → SquaredProfileParameter} {t τ C : ℝ} (r : Ioi (0:ℝ))
    (hc : ContDiffAt ℝ 5 (fun z => d.squaredSource (Γ z) r) (t,τ))
    (hj : ∀ i ≤ 5, ‖iteratedFDeriv ℝ i
      (fun z => d.squaredSource (Γ z) r*radialSourceWeight r) (t,τ)‖ ≤ C)
    {n : ℕ} (hn : n ≤ 4) :
    radialSourceWeight r * |iteratedDeriv n (fun u => d.centralSource Γ (u,τ) r) t| ≤ C := by
  have hcn : ContDiffAt ℝ (n+1) (fun z => d.squaredSource (Γ z) r*radialSourceWeight r) (t,τ) :=
    (hc.mul contDiffAt_const).of_le (by exact_mod_cast (by omega : n+1 ≤ 5))
  have hh := (RadialPower.norm_iteratedDeriv_central_le n t τ hcn).trans (hj (n+1) (by omega))
  have heq : (fun x => deriv (fun y => d.squaredSource (Γ (x,y)) r*radialSourceWeight r) τ)=
      (fun x => d.centralSource Γ (x,τ) r*radialSourceWeight r) := by
    funext x
    exact deriv_mul_const_field _
  rw [heq,iteratedDeriv_mul_const_field,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (radialSourceWeight_nonneg r.property.le)] at hh
  simpa only [mul_comm] using hh

theorem centralSource_aestronglyMeasurable (d : ComplexPotentialData)
    {Γ : ℝ×ℝ → SquaredProfileParameter} {t τ : ℝ}
    (hc : ∀ r : Ioi (0:ℝ), ContDiffAt ℝ 5 (fun z => d.squaredSource (Γ z) r) (t,τ)) :
    AEStronglyMeasurable (fun r : Ioi (0:ℝ) => d.centralSource Γ (t,τ) r)
      positiveRadiusMeasure := by
  apply RadialPower.aestronglyMeasurable_deriv_of_local
  · apply Eventually.of_forall
    intro σ
    exact ((d.squaredSource_continuousOn (Γ (t,σ))).comp_continuous continuous_subtype_val
      (fun r => (show (0:ℝ) < r from r.property).le)).aestronglyMeasurable
  · intro r
    exact ((hc r).comp (f := fun σ : ℝ => (t,σ)) τ
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- Genuine weighted L1 central-source error, uniformly on a central
parameter interval. The central value and its actual Taylor coefficient are
also integrable, with no additional measurability hypotheses. -/
theorem centralSource_uniform_L1_remainder (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀) (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {Γ : ℝ×ℝ → SquaredProfileParameter} (hΓ : ContDiffAt ℝ 5 Γ 0) (hzero : Γ 0=0)
    (he : ∀ᶠ z : ℝ×ℝ in 𝓝 0, ∀ r : Ioi (0:ℝ),
      d.squaredSource (Γ (-z.1,z.2)) r=d.squaredSource (Γ z) r) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ τ : ℝ, |τ| ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |d.centralSource Γ (Real.sqrt ρ,τ) r|) positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |d.centralSource Γ (0,τ) r|) positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |d.centralSourceCoefficient Γ τ r|) positiveRadiusMeasure ∧
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |d.centralSource Γ (Real.sqrt ρ,τ) r-d.centralSource Γ (0,τ) r-
          ρ*d.centralSourceCoefficient Γ τ r|) positiveRadiusMeasure ∧
      (∫ r : Ioi (0:ℝ), radialSourceWeight r *
        |d.centralSource Γ (Real.sqrt ρ,τ) r-d.centralSource Γ (0,τ) r-
          ρ*d.centralSourceCoefficient Γ τ r| ∂positiveRadiusMeasure) ≤ C*ρ^2 := by
  obtain ⟨b,hb,G,hGi,hG0,hjets,hbound⟩ :=
    d.centralSource_uniform_quadratic_remainder hK hbase hη₀ hupper hΓ hzero he
  have hI : 0 ≤ ∫ r, G r ∂positiveRadiusMeasure := integral_nonneg hG0
  refine ⟨b,(∫ r, G r ∂positiveRadiusMeasure)+1,hb,by linarith,?_⟩
  intro τ hτ ρ hρ
  have hz (t : ℝ) (ht : |t| ≤ b) : ‖(t,τ)‖ ≤ b := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using max_le ht hτ
  have hzeroT : |(0:ℝ)| ≤ b := by simpa using hb.le
  have hrootT : |Real.sqrt ρ| ≤ b := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).mpr ⟨hb.le,hρ.2⟩
  have hm (t : ℝ) (ht : |t| ≤ b) := d.centralSource_aestronglyMeasurable
    (fun r => (hjets (t,τ) (hz t ht) r).1)
  have hWm : AEStronglyMeasurable (fun r : Ioi (0:ℝ) => radialSourceWeight r)
      positiveRadiusMeasure := (radialSourceWeight_continuous.comp continuous_subtype_val).aestronglyMeasurable
  have hc (t : ℝ) (ht : |t| ≤ b) (r : Ioi (0:ℝ)) :
      ContDiffAt ℝ 4 (fun u => d.centralSource Γ (u,τ) r) t :=
    (RadialPower.secondPartial_contDiffAt 4 (hjets (t,τ) (hz t ht) r).1).comp
      (f := fun u : ℝ => (u,τ)) t (contDiffAt_id.prodMk contDiffAt_const)
  have hmZ : AEStronglyMeasurable (fun r : Ioi (0:ℝ) => d.centralSourceCoefficient Γ τ r)
      positiveRadiusMeasure := by
    apply AEStronglyMeasurable.const_mul
    apply RadialPower.aestronglyMeasurable_iteratedDeriv_two_of_local isOpen_Ioo
      (show (0:ℝ) ∈ Ioo (-b) b from ⟨by linarith,hb⟩)
    · intro t ht
      exact hm t (le_of_lt (abs_lt.mpr ht))
    · intro t ht r
      exact (hc t (le_of_lt (abs_lt.mpr ht)) r).of_le (by norm_num)
  have hsrc (t : ℝ) (ht : |t| ≤ b) :
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r*|d.centralSource Γ (t,τ) r|)
        positiveRadiusMeasure := by
    apply hGi.mono' (hWm.mul (hm t ht).norm)
    apply Eventually.of_forall
    intro r
    have hh := d.centralSource_weighted_jet_bound r (hjets (t,τ) (hz t ht) r).1
      (hjets (t,τ) (hz t ht) r).2 (n := 0) (by omega)
    change |radialSourceWeight r*(|d.centralSource Γ (t,τ) r|)| ≤ G r
    rw [abs_mul,abs_of_nonneg (radialSourceWeight_nonneg r.property.le),abs_abs]
    simpa only [iteratedDeriv_zero] using hh
  have hZi : Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r*|d.centralSourceCoefficient Γ τ r|)
      positiveRadiusMeasure := by
    apply hGi.mono' (hWm.mul hmZ.norm)
    apply Eventually.of_forall
    intro r
    have hh := d.centralSource_weighted_jet_bound r (hjets (0,τ) (hz 0 hzeroT) r).1
      (hjets (0,τ) (hz 0 hzeroT) r).2 (n := 2) (by omega)
    change |radialSourceWeight r*(|d.centralSourceCoefficient Γ τ r|)| ≤ G r
    rw [abs_mul,abs_of_nonneg (radialSourceWeight_nonneg r.property.le),abs_abs,
      centralSourceCoefficient,abs_mul]
    norm_num
    nlinarith [hG0 r]
  let e : Ioi (0:ℝ) → ℝ := fun r => radialSourceWeight r *
    |d.centralSource Γ (Real.sqrt ρ,τ) r-d.centralSource Γ (0,τ) r-
      ρ*d.centralSourceCoefficient Γ τ r|
  have hem : AEStronglyMeasurable e positiveRadiusMeasure :=
    hWm.mul (((hm _ hrootT).sub (hm 0 hzeroT)).sub (hmZ.const_mul ρ)).norm
  have he0 (r : Ioi (0:ℝ)) : 0 ≤ e r :=
    mul_nonneg (radialSourceWeight_nonneg r.property.le) (abs_nonneg _)
  have hei : Integrable e positiveRadiusMeasure :=
    (hGi.mul_const (ρ^2)).mono' hem (Eventually.of_forall (fun r => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (he0 r)] using hbound τ hτ ρ hρ r))
  refine ⟨hsrc _ hrootT,hsrc 0 hzeroT,hZi,hei,?_⟩
  have hh := integral_mono hei (hGi.mul_const (ρ^2)) (hbound τ hτ ρ hρ)
  rw [integral_mul_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ))

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.centralSource_weighted_jet_bound
#print axioms RadialShooting.ComplexPotentialData.centralSource_aestronglyMeasurable
#print axioms RadialShooting.ComplexPotentialData.centralSource_uniform_L1_remainder
