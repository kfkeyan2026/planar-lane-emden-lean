import SourceCentralL1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section
namespace RadialShooting.ComplexPotentialData

theorem centralSource_quadratic_remainder_of_jets (d : ComplexPotentialData)
    {Γ : ℝ×ℝ → SquaredProfileParameter} {b : ℝ} (hb : 0 < b)
    {G : Ioi (0:ℝ) → ℝ} (hG0 : ∀ r, 0 ≤ G r)
    (hjets : ∀ z, ‖z‖ ≤ b → ∀ r : Ioi (0:ℝ),
      ContDiffAt ℝ 5 (fun x => d.squaredSource (Γ x) r) z ∧
      ∀ n ≤ 5, ‖iteratedFDeriv ℝ n
        (fun x => d.squaredSource (Γ x) r*radialSourceWeight r) z‖ ≤ G r)
    (he : ∀ τ : ℝ, |τ| ≤ b → ∀ r : Ioi (0:ℝ),
      (fun z : ℝ×ℝ => d.squaredSource (Γ (-z.1,z.2)) r) =ᶠ[𝓝 (0,τ)]
        (fun z => d.squaredSource (Γ z) r)) :
    ∀ τ : ℝ, |τ| ≤ b → ∀ ρ ∈ Icc 0 (b^2), ∀ r : Ioi (0:ℝ),
      radialSourceWeight r * |d.centralSource Γ (Real.sqrt ρ,τ) r-
        d.centralSource Γ (0,τ) r-ρ*d.centralSourceCoefficient Γ τ r| ≤ G r*ρ^2 := by
  have hz (t τ : ℝ) (ht : |t| ≤ b) (hτ : |τ| ≤ b) : ‖(t,τ)‖ ≤ b := by
    simpa [Prod.norm_def,Real.norm_eq_abs] using (max_le ht hτ)
  intro τ hτ ρ hρ r
  let F : ℝ×ℝ → ℝ := fun z => d.squaredSource (Γ z) r*radialSourceWeight r
  have hc5 (t : ℝ) (ht : |t| ≤ b) : ContDiffAt ℝ 5 F (t,τ) :=
    ((hjets (t,τ) (hz t τ ht hτ) r).1).mul contDiffAt_const
  have hc (t : ℝ) (ht : t ∈ Icc 0 b) :
      ContDiffAt ℝ 4 (fun u => deriv (fun σ => F (u,σ)) τ) t := by
    have hh := RadialPower.secondPartial_contDiffAt 4
      (hc5 t (by simpa only [abs_of_nonneg ht.1] using ht.2))
    exact hh.comp (f := fun u : ℝ => (u,τ)) t (contDiffAt_id.prodMk contDiffAt_const)
  have hC (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖iteratedDeriv 4 (fun u => deriv (fun σ => F (u,σ)) τ) t‖ ≤ G r := by
    exact (RadialPower.norm_iteratedDeriv_central_le 4 t τ
      (hc5 t (by simpa only [abs_of_nonneg ht.1] using ht.2))).trans
        ((hjets (t,τ) (hz t τ (by simpa only [abs_of_nonneg ht.1] using ht.2) hτ) r).2 5 le_rfl)
  have heF : (fun z => F (-z.1,z.2)) =ᶠ[𝓝 (0,τ)] F := by
    filter_upwards [he τ hτ r] with z hz
    dsimp [F]
    rw [hz]
  have hh := RadialPower.locally_even_sqrt_remainder_bound hb hc
    (RadialPower.central_derivative_even_at heF) hC hρ
  have hfEq : (fun t => deriv (fun σ => F (t,σ)) τ)=
      (fun t => d.centralSource Γ (t,τ) r*radialSourceWeight r) := by
    funext t
    exact deriv_mul_const_field _
  rw [hfEq,iteratedDeriv_mul_const_field] at hh
  rw [show deriv (fun σ => F (Real.sqrt ρ,σ)) τ=
      d.centralSource Γ (Real.sqrt ρ,τ) r*radialSourceWeight r from congrFun hfEq (Real.sqrt ρ),
    show deriv (fun σ => F (0,σ)) τ=
      d.centralSource Γ (0,τ) r*radialSourceWeight r from congrFun hfEq 0] at hh
  have heq : d.centralSource Γ (Real.sqrt ρ,τ) r*radialSourceWeight r-
      d.centralSource Γ (0,τ) r*radialSourceWeight r-
      ρ • ((1/2:ℝ) • (iteratedDeriv 2 (fun t => d.centralSource Γ (t,τ) r) 0*
        radialSourceWeight r)) = radialSourceWeight r *
      (d.centralSource Γ (Real.sqrt ρ,τ) r-d.centralSource Γ (0,τ) r-
        ρ*d.centralSourceCoefficient Γ τ r) := by
    dsimp [centralSourceCoefficient]
    ring
  rw [heq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (radialSourceWeight_nonneg r.property.le)] at hh
  exact hh.trans (by nlinarith [mul_nonneg (hG0 r) (sq_nonneg ρ)])

theorem centralSource_L1_remainder_of_jets (d : ComplexPotentialData)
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
          ρ*d.centralSourceCoefficient Γ τ r| ∂positiveRadiusMeasure) ≤ ((∫ r, G r ∂positiveRadiusMeasure)+1)*ρ^2 := by
  have hbound := d.centralSource_quadratic_remainder_of_jets hb hG0 hjets he
  have hI : 0 ≤ ∫ r, G r ∂positiveRadiusMeasure := integral_nonneg hG0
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

#print axioms RadialShooting.ComplexPotentialData.centralSource_quadratic_remainder_of_jets
#print axioms RadialShooting.ComplexPotentialData.centralSource_L1_remainder_of_jets
