import LinearCoreLogWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace RadialPower.ProjectedLinear
open Residual ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual manuscript star gauge controls the genuine logarithmic
forcing integral. Finiteness of that gauge and of the integral are proved. -/
theorem actual_core_forcing_log_bound {N:ℕ} {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {ρ H σ:ℝ} (hρ:0<ρ) (hH:0≤H) (hσ:0<σ) :
    ∃C:ℝ,0<C ∧ ∀p κ:ℝ,1≤p→0<κ→∀ell:Fin N→ℝ,(∀j,|ell j|≤H)→
      ∀ξ:Fin N→E,(∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))→
      ∀i:Fin N,ball (ξ i) (3*ρ)⊆Ω→∀f:E→ℝ,ContinuousOn f (closure Ω)→
      let δ:=fun j=>Real.exp (-(p*concentrationRate κ+ell j))
      IntegrableOn (fun x:E=>|Real.log (‖x-ξ i‖/δ i)| *|f x|) (ball (ξ i) (3*ρ)) ∧
      (∫x in ball (ξ i) (3*ρ),|Real.log (‖x-ξ i‖/δ i)| *|f x|)≤
        C*p*starGauge Ω (residualWeight σ δ ξ) f := by
  obtain ⟨C,hC,hW⟩:=actual_residualWeight_log_core (N:=N) hρ hH hσ
  refine ⟨C,hC,?_⟩
  intro p κ hp hκ ell hell ξ hsep i hi f hf
  dsimp only
  let δ:=fun j=>Real.exp (-(p*concentrationRate κ+ell j))
  let L:=fun x:E=>|Real.log (‖x-ξ i‖/δ i)|
  let T:=starGauge Ω (residualWeight σ δ ξ) f
  obtain ⟨_,hT,hpoint⟩:=continuous_datum_starGauge hb hf
    (fun x _=>(residualWeight_bounds σ δ ξ (fun _=>Real.exp_pos _) x).1)
  obtain ⟨hI,hIb⟩:=hW p κ hp hκ ell hell ξ hsep i
  have hLm:Measurable L :=
    (Real.measurable_log.comp ((continuous_id.sub continuous_const).norm.div_const (δ i)).measurable).abs
  have hfm:AEStronglyMeasurable (fun x:E=>L x*|f x|) (volume.restrict (ball (ξ i) (3*ρ))) :=
    hLm.aestronglyMeasurable.mul ((hf.mono (hi.trans subset_closure)).abs.aestronglyMeasurable measurableSet_ball)
  have hbound:∀x∈ball (ξ i) (3*ρ),L x*|f x|≤T*(L x*residualWeight σ δ ξ x) := by
    intro x hx
    have hh:=mul_le_mul_of_nonneg_left (hpoint x (hi hx)) (abs_nonneg (Real.log (‖x-ξ i‖/δ i)))
    simpa only [mul_left_comm,L,T] using hh
  have hF:IntegrableOn (fun x:E=>L x*|f x|) (ball (ξ i) (3*ρ)) := by
    apply (hI.const_mul T).mono' hfm
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact hbound x hx
  refine ⟨hF,?_⟩
  have hInt:=integral_mono_ae hF (hI.const_mul T)
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx; exact hbound x hx)
  rw [integral_const_mul] at hInt
  have hh:=hInt.trans (mul_le_mul_of_nonneg_left hIb hT)
  simpa only [L,T,mul_comm,mul_left_comm,mul_assoc] using hh

end RadialPower.ProjectedLinear
