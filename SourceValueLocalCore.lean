import SourceCentralParameterUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section
namespace RadialShooting.ComplexPotentialData

def sourceValueCoefficient (d : ComplexPotentialData)
    (Γ : ℝ×ℝ → SquaredProfileParameter) (τ r : ℝ) : ℝ :=
  (1/2:ℝ)*iteratedDeriv 2 (fun t => d.squaredSource (Γ (t,τ)) r) 0

def ValueL1QuadraticBound (d : ComplexPotentialData)
    (Γ : ℝ×ℝ → SquaredProfileParameter) (C τ ρ : ℝ) : Prop :=
  Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
    |d.squaredSource (Γ (Real.sqrt ρ,τ)) r|) positiveRadiusMeasure ∧
  Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
    |d.squaredSource (Γ (0,τ)) r|) positiveRadiusMeasure ∧
  Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
    |d.sourceValueCoefficient Γ τ r|) positiveRadiusMeasure ∧
  Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
    |d.squaredSource (Γ (Real.sqrt ρ,τ)) r-d.squaredSource (Γ (0,τ)) r-
      ρ*d.sourceValueCoefficient Γ τ r|) positiveRadiusMeasure ∧
  (∫ r : Ioi (0:ℝ), radialSourceWeight r *
    |d.squaredSource (Γ (Real.sqrt ρ,τ)) r-d.squaredSource (Γ (0,τ)) r-
      ρ*d.sourceValueCoefficient Γ τ r| ∂positiveRadiusMeasure) ≤ C*ρ^2

theorem ValueL1QuadraticBound.mono {d : ComplexPotentialData}
    {Γ : ℝ×ℝ → SquaredProfileParameter} {C D τ ρ : ℝ}
    (h : d.ValueL1QuadraticBound Γ C τ ρ) (hCD : C ≤ D) :
    d.ValueL1QuadraticBound Γ D τ ρ :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2.trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg ρ))⟩

theorem sourceValue_weighted_jet_bound (d : ComplexPotentialData)
    {Γ : ℝ×ℝ → SquaredProfileParameter} {t τ C : ℝ} (r : Ioi (0:ℝ))
    (hc : ContDiffAt ℝ 5 (fun x => d.squaredSource (Γ x) r) (t,τ))
    (hj : ∀ n ≤ 5, ‖iteratedFDeriv ℝ n
      (fun x => d.squaredSource (Γ x) r*radialSourceWeight r) (t,τ)‖ ≤ C)
    {n : ℕ} (hn : n ≤ 5) :
    radialSourceWeight r * |iteratedDeriv n (fun u => d.squaredSource (Γ (u,τ)) r) t| ≤ C := by
  have hh := (RadialPower.norm_iteratedDeriv_fst_slice_le n t τ
    ((hc.mul contDiffAt_const).of_le (by exact_mod_cast hn))).trans (hj n hn)
  rw [iteratedDeriv_mul_const_field,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (radialSourceWeight_nonneg r.property.le),mul_comm] at hh
  exact hh

theorem sourceValue_L1_remainder_of_jets (d : ComplexPotentialData)
    {Γ : ℝ×ℝ → SquaredProfileParameter} {b : ℝ} (hb : 0 < b)
    {G : Ioi (0:ℝ) → ℝ} (hG0 : ∀ r, 0 ≤ G r)
    (hjets : ∀ z, ‖z‖ ≤ b → ∀ r : Ioi (0:ℝ),
      ContDiffAt ℝ 5 (fun x => d.squaredSource (Γ x) r) z ∧
      ∀ n ≤ 5, ‖iteratedFDeriv ℝ n
        (fun x => d.squaredSource (Γ x) r*radialSourceWeight r) z‖ ≤ G r)
    (he : ∀ τ : ℝ, |τ| ≤ b → ∀ r : Ioi (0:ℝ),
      (fun z : ℝ×ℝ => d.squaredSource (Γ (-z.1,z.2)) r) =ᶠ[𝓝 (0,τ)]
        (fun z => d.squaredSource (Γ z) r))
    (hGi : Integrable G positiveRadiusMeasure) :
    ∀ τ : ℝ, |τ| ≤ b → ∀ ρ ∈ Icc 0 (b^2),
      d.ValueL1QuadraticBound Γ ((∫ r, G r ∂positiveRadiusMeasure)+1) τ ρ := by
  intro τ hτ ρ hρ
  have hz (t : ℝ) (ht : |t| ≤ b) : ‖(t,τ)‖ ≤ b := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using max_le ht hτ
  have hzeroT : |(0:ℝ)| ≤ b := by simpa using hb.le
  have hrootT : |Real.sqrt ρ| ≤ b := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).mpr ⟨hb.le,hρ.2⟩
  have hc (t : ℝ) (ht : |t| ≤ b) (r : Ioi (0:ℝ)) :
      ContDiffAt ℝ 4 (fun u => d.squaredSource (Γ (u,τ)) r) t :=
    ((hjets (t,τ) (hz t ht) r).1.of_le (by norm_num)).comp
      (f := fun u : ℝ => (u,τ)) t (contDiffAt_id.prodMk contDiffAt_const)
  have hm (t : ℝ) : AEStronglyMeasurable
      (fun r : Ioi (0:ℝ) => d.squaredSource (Γ (t,τ)) r) positiveRadiusMeasure :=
    ((d.squaredSource_continuousOn _).comp_continuous continuous_subtype_val
      (fun r => (show 0 < (r:ℝ) from r.property).le)).aestronglyMeasurable
  have hWm : AEStronglyMeasurable (fun r : Ioi (0:ℝ) => radialSourceWeight r)
      positiveRadiusMeasure := (radialSourceWeight_continuous.comp continuous_subtype_val).aestronglyMeasurable
  have hmZ : AEStronglyMeasurable (fun r : Ioi (0:ℝ) => d.sourceValueCoefficient Γ τ r)
      positiveRadiusMeasure := by
    apply AEStronglyMeasurable.const_mul
    apply RadialPower.aestronglyMeasurable_iteratedDeriv_two_of_local isOpen_Ioo
      (show (0:ℝ) ∈ Ioo (-b) b from ⟨by linarith,hb⟩)
    · intro t _
      exact hm t
    · intro t ht r
      exact (hc t (le_of_lt (abs_lt.mpr ht)) r).of_le (by norm_num)
  have hsrc (t : ℝ) (ht : |t| ≤ b) :
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r*|d.squaredSource (Γ (t,τ)) r|)
        positiveRadiusMeasure := by
    apply hGi.mono' (hWm.mul (hm t).norm)
    apply Eventually.of_forall
    intro r
    have hh := d.sourceValue_weighted_jet_bound r (hjets (t,τ) (hz t ht) r).1
      (hjets (t,τ) (hz t ht) r).2 (n := 0) (by omega)
    change |radialSourceWeight r*(|d.squaredSource (Γ (t,τ)) r|)| ≤ G r
    rw [abs_mul,abs_of_nonneg (radialSourceWeight_nonneg r.property.le),abs_abs]
    simpa only [iteratedDeriv_zero] using hh
  have hZi : Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r*|d.sourceValueCoefficient Γ τ r|)
      positiveRadiusMeasure := by
    apply hGi.mono' (hWm.mul hmZ.norm)
    apply Eventually.of_forall
    intro r
    have hh := d.sourceValue_weighted_jet_bound r (hjets (0,τ) (hz 0 hzeroT) r).1
      (hjets (0,τ) (hz 0 hzeroT) r).2 (n := 2) (by omega)
    change |radialSourceWeight r*(|d.sourceValueCoefficient Γ τ r|)| ≤ G r
    rw [abs_mul,abs_of_nonneg (radialSourceWeight_nonneg r.property.le),abs_abs,
      sourceValueCoefficient,abs_mul]
    norm_num
    nlinarith [hG0 r]
  let e : Ioi (0:ℝ) → ℝ := fun r => radialSourceWeight r *
    |d.squaredSource (Γ (Real.sqrt ρ,τ)) r-d.squaredSource (Γ (0,τ)) r-
      ρ*d.sourceValueCoefficient Γ τ r|
  have he0 (r : Ioi (0:ℝ)) : 0 ≤ e r :=
    mul_nonneg (radialSourceWeight_nonneg r.property.le) (abs_nonneg _)
  have hbound (r : Ioi (0:ℝ)) : e r ≤ G r*ρ^2 := by
    let F : ℝ → ℝ := fun t => d.squaredSource (Γ (t,τ)) r*radialSourceWeight r
    have hFc (t : ℝ) (ht : t ∈ Icc 0 b) : ContDiffAt ℝ 4 F t :=
      (hc t (by simpa only [abs_of_nonneg ht.1] using ht.2) r).mul contDiffAt_const
    have hFj (t : ℝ) (ht : t ∈ Icc 0 b) : ‖iteratedDeriv 4 F t‖ ≤ G r := by
      have ht' : |t| ≤ b := by simpa only [abs_of_nonneg ht.1] using ht.2
      exact (RadialPower.norm_iteratedDeriv_fst_slice_le 4 t τ
        (((hjets (t,τ) (hz t ht') r).1.mul contDiffAt_const).of_le (by norm_num))).trans
          ((hjets (t,τ) (hz t ht') r).2 4 (by omega))
    have ht : Tendsto (fun t : ℝ => (t,τ)) (𝓝 0) (𝓝 (0,τ)) :=
      continuousAt_id.prodMk continuousAt_const
    have hFe : (fun t => F (-t)) =ᶠ[𝓝 0] F := by
      filter_upwards [ht.eventually (he τ hτ r)] with t hte
      dsimp [F]
      rw [hte]
    have hh := RadialPower.locally_even_sqrt_remainder_bound hb hFc hFe hFj hρ
    change ‖d.squaredSource (Γ (Real.sqrt ρ,τ)) r*radialSourceWeight r-
      d.squaredSource (Γ (0,τ)) r*radialSourceWeight r-
      ρ • ((1/2:ℝ) • iteratedDeriv 2
        (fun t => d.squaredSource (Γ (t,τ)) r*radialSourceWeight r) 0)‖ ≤ _ at hh
    rw [iteratedDeriv_mul_const_field] at hh
    have heq : d.squaredSource (Γ (Real.sqrt ρ,τ)) r*radialSourceWeight r-
        d.squaredSource (Γ (0,τ)) r*radialSourceWeight r-
        ρ • ((1/2:ℝ) • (iteratedDeriv 2 (fun t => d.squaredSource (Γ (t,τ)) r) 0*
          radialSourceWeight r)) = radialSourceWeight r *
        (d.squaredSource (Γ (Real.sqrt ρ,τ)) r-d.squaredSource (Γ (0,τ)) r-
          ρ*d.sourceValueCoefficient Γ τ r) := by
      dsimp [sourceValueCoefficient]
      ring
    rw [heq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (radialSourceWeight_nonneg r.property.le)] at hh
    exact hh.trans (by nlinarith [mul_nonneg (hG0 r) (sq_nonneg ρ)])
  have hem : AEStronglyMeasurable e positiveRadiusMeasure :=
    hWm.mul (((hm _).sub (hm 0)).sub (hmZ.const_mul ρ)).norm
  have hei : Integrable e positiveRadiusMeasure :=
    (hGi.mul_const (ρ^2)).mono' hem (Eventually.of_forall (fun r => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (he0 r)] using hbound r))
  refine ⟨hsrc _ hrootT,hsrc 0 hzeroT,hZi,hei,?_⟩
  have hh := integral_mono hei (hGi.mul_const (ρ^2)) hbound
  rw [integral_mul_const] at hh
  have hI : 0 ≤ ∫ r, G r ∂positiveRadiusMeasure := integral_nonneg hG0
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ))

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.sourceValueCoefficient
#print axioms RadialShooting.ComplexPotentialData.ValueL1QuadraticBound
#print axioms RadialShooting.ComplexPotentialData.ValueL1QuadraticBound.mono
#print axioms RadialShooting.ComplexPotentialData.sourceValue_weighted_jet_bound
#print axioms RadialShooting.ComplexPotentialData.sourceValue_L1_remainder_of_jets
