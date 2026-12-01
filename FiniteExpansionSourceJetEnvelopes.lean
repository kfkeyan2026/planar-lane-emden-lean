import FiniteExpansionPotentialEnvelopes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem squaredSource_jet_envelopes (d : ComplexPotentialData) (N : ℕ)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ d.radius ∧ (N:ℝ)*ε^2 < 1 ∧
      ∀ n ≤ N, ∃ G : Ioi (0:ℝ) → ℝ,
        Integrable G positiveRadiusMeasure ∧ (∀ r, 0 ≤ G r) ∧
        ∀ p : SquaredProfileParameter, ‖p‖ ≤ ε →
          ∀ r : Ioi (0:ℝ), radialSourceWeight r *
            ‖iteratedFDeriv ℝ n (fun q => d.squaredSource q r) p‖ ≤ G r := by
  have hW : ∀ r > 0, 1 ≤ globalLogWeight d.B r := fun r hr =>
    (radialLogWeight_ge_one hr.le).trans
      (globalLogWeight_comparable d.B_nonneg d.B_integrable hr.le).1
  obtain ⟨δ,η,hδ,hη,_,hN,hG⟩ :=
    RadialPower.squaredParameterSource_uniform_weighted_jet_envelope N C₀ hK d.radius_pos
      hW hbase d.moments
  let ε := min δ (min η (min η₀ d.radius))
  have he : 0 < ε := lt_min hδ (lt_min hη (lt_min hη₀ d.radius_pos))
  have hed : ε ≤ δ := min_le_left _ _
  have heη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have heη₀ : ε ≤ η₀ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have her : ε ≤ d.radius := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hNe : (N:ℝ)*ε^2 < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hed 2) (Nat.cast_nonneg N)).trans_lt hN
  refine ⟨ε,he,her,hNe,?_⟩
  intro n hn
  obtain ⟨G,hGi,hG0,hGb⟩ := hG n
  refine ⟨fun r => radialSourceWeight r*G r,
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hGi,
    fun r => mul_nonneg (radialSourceWeight_nonneg r.property.le) (hG0 r r.property),?_⟩
  intro p hp
  have hpt : |p.1| ≤ ε := (norm_fst_le p).trans hp
  have hpy : ‖p.2‖ ≤ ε := (norm_snd_le p).trans hp
  have hpn : (n:ℝ)*p.1^2 < 1 := by
    have ht : p.1^2 ≤ ε^2 := by nlinarith [sq_abs p.1,abs_nonneg p.1]
    exact (mul_le_mul (by exact_mod_cast hn) ht (sq_nonneg p.1)
      (Nat.cast_nonneg N)).trans_lt hNe
  have hv : ∀ r > 0, |(profileExtend p.2 r).re| ≤ η := by
    intro r _
    exact ((Complex.abs_re_le_norm _).trans (profileExtend_norm p.2 r)).trans (hpy.trans heη)
  have hu : ∀ r > 0, d.base r+globalLogWeight d.B r*(profileExtend p.2 r).re ≤ C₀ := by
    intro r hr
    have hv' := ((Complex.re_le_norm _).trans (profileExtend_norm p.2 r)).trans (hpy.trans heη₀)
    have hm := mul_le_mul_of_nonneg_left hv' (globalLogWeight_pos d.B hr.le).le
    nlinarith [hupper r hr]
  have hb : ∀ r > 0,
      ‖iteratedFDeriv ℝ n RadialPower.squaredParameterSource (p.1,d.powerArgument p.2 r)‖*
        (globalLogWeight d.B r)^n ≤ G r := by
    intro r hr
    exact hGb (fun r => (profileExtend p.2 r).re) hv hu n hn p.1 (hpt.trans hed) r hr
  intro r
  exact mul_le_mul_of_nonneg_left
    ((d.squaredSource_iteratedFDeriv_norm n r.property.le hpn).trans (hb r r.property))
    (radialSourceWeight_nonneg r.property.le)

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredSource_jet_envelopes
