import SourceCentralEnvelope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
theorem central_derivative_even_at {F : ℝ×ℝ → ℝ} {τ : ℝ}
    (he : (fun z => F (-z.1,z.2)) =ᶠ[𝓝 (0,τ)] F) :
    (fun t => deriv (fun σ => F (-t,σ)) τ) =ᶠ[𝓝 0]
      (fun t => deriv (fun σ => F (t,σ)) τ) := by
  have hz : Tendsto (fun t : ℝ => (t,τ)) (𝓝 0) (𝓝 (0,τ)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hz.eventually (eventually_eventually_nhds.mpr he)] with t ht
  have hτ : Tendsto (fun σ : ℝ => (t,σ)) (𝓝 τ) (𝓝 (t,τ)) :=
    continuousAt_const.prodMk continuousAt_id
  have hh : (fun σ => F (-t,σ)) =ᶠ[𝓝 τ] (fun σ => F (t,σ)) := hτ.eventually ht
  exact hh.deriv_eq
end RadialPower

namespace RadialShooting.ComplexPotentialData

def centralSource (d : ComplexPotentialData) (Γ : ℝ×ℝ → SquaredProfileParameter)
    (z : ℝ×ℝ) (r : ℝ) : ℝ := deriv (fun τ => d.squaredSource (Γ (z.1,τ)) r) z.2

def centralSourceCoefficient (d : ComplexPotentialData)
    (Γ : ℝ×ℝ → SquaredProfileParameter) (τ r : ℝ) : ℝ :=
  (1/2:ℝ)*iteratedDeriv 2 (fun t => d.centralSource Γ (t,τ) r) 0

/-- The same integrable majorant controls every nearby central slice. -/
theorem centralSource_uniform_quadratic_remainder (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀) (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {Γ : ℝ×ℝ → SquaredProfileParameter} (hΓ : ContDiffAt ℝ 5 Γ 0) (hzero : Γ 0=0)
    (he : ∀ᶠ z : ℝ×ℝ in 𝓝 0, ∀ r : Ioi (0:ℝ),
      d.squaredSource (Γ (-z.1,z.2)) r=d.squaredSource (Γ z) r) :
    ∃ b : ℝ, 0 < b ∧ ∃ G : Ioi (0:ℝ) → ℝ,
      Integrable G positiveRadiusMeasure ∧ (∀ r, 0 ≤ G r) ∧
      (∀ z, ‖z‖ ≤ b → ∀ r : Ioi (0:ℝ),
        ContDiffAt ℝ 5 (fun x => d.squaredSource (Γ x) r) z ∧
        ∀ n ≤ 5, ‖iteratedFDeriv ℝ n
          (fun x => d.squaredSource (Γ x) r*radialSourceWeight r) z‖ ≤ G r) ∧
      ∀ τ : ℝ, |τ| ≤ b → ∀ ρ ∈ Icc 0 (b^2), ∀ r : Ioi (0:ℝ),
        radialSourceWeight r * |d.centralSource Γ (Real.sqrt ρ,τ) r-
          d.centralSource Γ (0,τ) r-ρ*d.centralSourceCoefficient Γ τ r| ≤ G r*ρ^2 := by
  obtain ⟨b₀,hb₀,G,hGi,hG0,hjets⟩ :=
    d.squaredSource_joint_fifth_envelope hK hbase hη₀ hupper hΓ hzero
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp he
  let b := min b₀ (a/2)
  have hb : 0 < b := lt_min hb₀ (half_pos ha)
  have hbb : b ≤ b₀ := min_le_left _ _
  have hba : b < a := (min_le_right _ _).trans_lt (by linarith)
  have hz (t τ : ℝ) (ht : |t| ≤ b) (hτ : |τ| ≤ b) : ‖(t,τ)‖ ≤ b₀ := by
    have hh : ‖(t,τ)‖ ≤ b := by simpa [Prod.norm_def,Real.norm_eq_abs] using (max_le ht hτ)
    exact hh.trans hbb
  refine ⟨b,hb,G,hGi,hG0,(fun z hzb r => hjets z (hzb.trans hbb) r),?_⟩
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
    have hmem : ((0:ℝ),τ) ∈ Metric.ball (0:ℝ×ℝ) a := by
      simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_zero,
        max_eq_right (abs_nonneg τ)]
      exact hτ.trans_lt hba
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hza
    dsimp [F]
    rw [hball hza r]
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

end RadialShooting.ComplexPotentialData

#print axioms RadialPower.central_derivative_even_at
#print axioms RadialShooting.ComplexPotentialData.centralSource
#print axioms RadialShooting.ComplexPotentialData.centralSourceCoefficient
#print axioms RadialShooting.ComplexPotentialData.centralSource_uniform_quadratic_remainder
