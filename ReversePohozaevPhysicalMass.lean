import NecessaryActualEnergyIdentity
import NecessaryActualTightness
import LinearCoreAffineIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.ReversePohozaev
open RadialPower.LocalDefects RadialPower.LocalDefects.PositiveLocalSequence
  RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem plane_closedBall_integral_eq_ball (f : E → ℝ) (ξ : E) (r : ℝ) :
    (∫ x in closedBall ξ r, f x) = ∫ x in ball ξ r, f x := by
  apply setIntegral_congr_set (f := f) (s := closedBall ξ r) (t := ball ξ r)
  have he : ∀ᵐ x ∂(volume : Measure E), x ∉ sphere ξ r :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume ξ r)
  filter_upwards [he] with x hx
  simp only [mem_sphere] at hx
  change (dist x ξ ≤ r) = (dist x ξ < r)
  exact propext ⟨fun h => lt_of_le_of_ne h hx, fun h => h.le⟩

/-- Literal normalized core mass equals the physical PDE source mass;
the normalization balance and change of variables are proved internally. -/
theorem normalized_power_integral {p q δ A B ρ : ℝ} (hp : 0 < p)
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hbal : δ^2*q*B^p/A=1) (w : E → ℝ) (ξ : E)
    (hw : ∀ x ∈ ball ξ ρ, 0 ≤ w x) :
    (∫ y in ball (0 : E) (ρ/δ), (1+p*(w (ξ+δ • y)/B-1)/p)^p) =
      (q/A)*(∫ x in ball ξ ρ, (w x)^p) := by
  have hBp : 0 < B^p := Real.rpow_pos_of_pos hB p
  have hcoef : (q/A)*δ^2=1/B^p := by
    have hb : δ^2*q*B^p=A := (div_eq_one_iff_eq hA.ne').mp hbal
    field_simp [hA.ne',hBp.ne']
    nlinarith only [hb]
  rw [integral_ball_affine_scale _ ξ hδ ρ, ← mul_assoc, hcoef]
  have he : (fun y => (1+p*(w (ξ+δ • y)/B-1)/p)^p) =ᵐ[volume.restrict (ball (0 : E) (ρ/δ))]
      (fun y => (w (ξ+δ • y))^p/B^p) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hn : 1+p*(w (ξ+δ • y)/B-1)/p=w (ξ+δ • y)/B := by
      field_simp [hp.ne']
      ring
    rw [hn]
    exact Real.div_rpow (hw _ ((affine_core_mem_iff hδ ξ y ρ).mpr hy)) hB.le p
  rw [integral_congr_ae he]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  ring

theorem actual_sources_physical_integrals {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) (n : ℕ) :
    (∫ x, s.sourceU n x) = (s.q n/s.A n)*(∫ x in ball (s.ξ n) s.ρ, ((s.solution n).v x)^(s.p n)) ∧
    (∫ x, s.sourceV n x) = (s.p n/s.B n)*(∫ x in ball (s.ξ n) s.ρ, ((s.solution n).u x)^(s.q n)) := by
  rw [(s.source_total_integrals n).1,(s.source_total_integrals n).2]
  constructor
  · exact normalized_power_integral (s.p_pos n) (s.δ_pos n) (s.A_pos n) (s.B_pos n)
      (s.balance_u n) (s.solution n).v (s.ξ n)
      (fun x hx => ((s.solution n).positive_v x (s.local_interior n (ball_subset_closedBall hx))).le)
  · exact normalized_power_integral (s.q_pos n) (s.δ_pos n) (s.B_pos n) (s.A_pos n)
      (s.balance_v n) (s.solution n).u (s.ξ n)
      (fun x hx => ((s.solution n).positive_u x (s.local_interior n (ball_subset_closedBall hx))).le)

end RadialPower.ReversePohozaev
