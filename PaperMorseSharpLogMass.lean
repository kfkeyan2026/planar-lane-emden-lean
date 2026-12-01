import PaperMorseSharpPotentialMass
import LinearCoreLogForcing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell RadialPower.Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem concentration_error_times_p_sq_tendsto {k₀ k₁ η:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hη:0<η)
    (p κ:ℕ→ℝ) (hp:Tendsto p atTop atTop) (hκ:∀n,κ n∈Icc k₀ k₁) :
    Tendsto (fun n=>(p n)^2*(Real.exp (-(p n*concentrationRate (κ n))))^η)
      atTop (𝓝 0) := by
  have hh:=(concentration_error_times_p_tendsto hk₀ hk (half_pos hη) p κ hp hκ).pow 2
  simp only [zero_pow (by decide : 2≠0)] at hh
  apply hh.congr
  intro n
  rw [mul_pow]
  congr 1
  rw [←Real.rpow_natCast (Real.exp (-(p n*concentrationRate (κ n)))^(η/2)) 2,
    ←Real.rpow_mul (Real.exp_nonneg _)]
  congr 1
  norm_num

/-- The true sharp-potential perturbation remains negligible against the
singular rescaled logarithm. Its possible O(p) logarithmic loss is paid by
the actual exponential correction estimate. -/
theorem actual_sharp_core_log_difference_zero {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (i:Fin N) (side:Bool) (w:ℕ→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω)) (hwb:∀n,∀x∈closure Ω,|w n x|≤M) :
    let q:=fun n=>if side then (d n).sharpPotentialU (z n) else (d n).sharpPotentialV (z n)
    let q₀:=fun n=>if side then (d n).potentialU else (d n).potentialV
    (∀n,IntegrableOn (fun x=>Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*
      ((q n x-q₀ n x)*w n x)) (ball ((d n).ξ i) (3*ρ))) ∧
    Tendsto (fun n=>∫x in ball ((d n).ξ i) (3*ρ),
      Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*((q n x-q₀ n x)*w n x)) atTop (𝓝 0) := by
  intro q q₀
  let f:ℕ→E→ℝ:=fun n x=>(q n x-q₀ n x)*w n x
  let W:=fun n=>residualWeight σ (fun j=>(d n).cellScale j) (d n).ξ
  have hfc(n:ℕ):ContinuousOn (f n) (closure Ω):=by
    cases side
    · exact (((d n).sharpPotentialV_continuous (z n)).sub (d n).potentials_continuous.2).mul (hwc n)
    · exact (((d n).sharpPotentialU_continuous (z n)).sub (d n).potentials_continuous.1).mul (hwc n)
  obtain ⟨Cf,hCf,hforce⟩:=actual_core_forcing_log_bound (N:=N) hb hρ hH hσ
  have hi(n:ℕ):ball ((d n).ξ i) (3*ρ)⊆Ω:=
    (ball_subset_ball (by linarith)).trans (hinside (d n).ξ (d n).hξ i)
  have hbound(n:ℕ):=
    hforce (d n).p (d n).κ (d n).hp.le (hk₀.trans_le (d n).hκ.1)
      (fun j=>((d n).z j).1) (fun j=>((d n).hz j).1) (d n).ξ
      (hsep (d n).ξ (d n).hξ) i (hi n) (f n) (hfc n)
  have hfi(n:ℕ):IntegrableOn (fun x=>Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*f n x)
      (ball ((d n).ξ i) (3*ρ)) := by
    apply (hbound n).1.mono'
      ((Real.measurable_log.comp ((continuous_id.sub continuous_const).norm.div_const _).measurable
        ).aestronglyMeasurable.mul ((hfc n).mono ((hi n).trans subset_closure)
          |>.aestronglyMeasurable measurableSet_ball))
    exact ae_of_all _ (fun x=>by
      change ‖Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*f n x‖≤
        |Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)| *|f n x|
      simp only [Real.norm_eq_abs,abs_mul,le_refl])
  refine ⟨hfi,?_⟩
  obtain ⟨P,C,_hP,hC,hpoint⟩:=actual_sharp_potential_difference ho hb hg hholder hα hα1
    hJ hk₀ hk (by linarith) hm hρ hH hCg hCr hη hMZ hK hinside
  have hgauge:∀ᶠn in atTop,starGauge Ω (W n) (f n)≤
      M*C*(d n).p*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η:=by
    filter_upwards [hp.eventually_ge_atTop P] with n hn
    have hpn:0<(d n).p:=zero_lt_one.trans (d n).hp
    apply (starGauge_bound (by positivity) ?_).2
    intro x hx
    apply (div_le_iff₀ (zero_lt_one.trans_le
      (residualWeight_bounds σ _ _ (fun j=>(d n).cellScale_pos j) x).1)).mpr
    have hd:|q n x-q₀ n x|≤C*(d n).p*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η*W n x:=by
      have hh:=(hpoint (d n) hn (z n) (hz n)).1 x hx
      cases side
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hh
      · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hh
    have hWn:0≤W n x:=zero_le_one.trans (residualWeight_bounds σ _ _ (fun j=>(d n).cellScale_pos j) x).1
    dsimp only [f]
    rw [abs_mul]
    exact (mul_le_mul hd (hwb n x (subset_closure hx)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hnorm:∀ᶠn in atTop,
      ‖∫x in ball ((d n).ξ i) (3*ρ),Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*f n x‖≤
      (Cf*M*C)*((d n).p^2*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η):=by
    filter_upwards [hgauge] with n hn
    have hi':=norm_integral_le_integral_norm
      (fun x=>Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*f n x)
      (μ:=volume.restrict (ball ((d n).ξ i) (3*ρ)))
    simp only [Real.norm_eq_abs,abs_mul] at hi'
    have hh:=hi'.trans (hbound n).2
    exact hh.trans ((mul_le_mul_of_nonneg_left hn (mul_nonneg hCf.le (by linarith [(d n).hp]))
      ).trans_eq (by ring))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hnorm
  simpa only [mul_zero] using
    (concentration_error_times_p_sq_tendsto hk₀ hk hη (fun n=>(d n).p) (fun n=>(d n).κ)
      hp (fun n=>(d n).hκ)).const_mul (Cf*M*C)

end PlanarArxiv.Construction
