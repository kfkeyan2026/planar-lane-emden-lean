import NonlinearHarmonicTranslatedJets
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.ReducedC1
open NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Interior harmonic estimates upgrade genuine uniform C0 parameter
continuity to joint continuity of the actual first two spatial jets. -/
theorem harmonic_family_spatial_jet_joint_continuousOn
    {T : Type*} [TopologicalSpace T] {U : Set T} (hU : IsOpen U)
    {Ω : Set E} [CompactSpace (closure Ω)] (hΩ : IsOpen Ω)
    (F : T → C(closure Ω,ℝ)) (hF : ContinuousOn F U)
    (H : T → E → ℝ)
    (he : ∀ t ∈ U, ∀ x : closure Ω, H t x=F t x)
    (hh : ∀ t ∈ U, HarmonicOnNhd (H t) Ω)
    (j : ℕ) (hj : j≤2) :
    ContinuousOn (fun z : T × E => iteratedFDeriv ℝ j (H z.1) z.2) (U ×ˢ Ω) := by
  intro z hz
  obtain ⟨R,hR,hball⟩ := isOpen_iff.mp hΩ z.2 hz.2
  obtain ⟨C,hC,hbound⟩ := physical_harmonic_uniform_two_jet_bound hR
  have hbase : ContinuousAt (iteratedFDeriv ℝ j (H z.1)) z.2 :=
    ((hh z.1 hz.1 z.2 hz.2).1.continuousAt_iteratedFDeriv
      (by exact_mod_cast hj))
  have hAt : ContinuousAt F z.1 := hF.continuousAt (hU.mem_nhds hz.1)
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hparam : ∀ᶠ w : T × E in 𝓝 z, ‖F w.1-F z.1‖ < ε/(2*C) := by
    have hh' := ((Metric.tendsto_nhds.mp hAt) (ε/(2*C)) (by positivity))
    simpa only [dist_eq_norm] using continuous_fst.continuousAt.tendsto.eventually hh'
  have hspace : ∀ᶠ w : T × E in 𝓝 z,
      dist (iteratedFDeriv ℝ j (H z.1) w.2) (iteratedFDeriv ℝ j (H z.1) z.2)<ε/2 :=
    continuous_snd.continuousAt.tendsto.eventually
      ((Metric.tendsto_nhds.mp hbase) (ε/2) (by positivity))
  have htu : ∀ᶠ w : T × E in 𝓝 z, w.1∈U :=
    continuous_fst.continuousAt.tendsto.eventually (hU.mem_nhds hz.1)
  have hxb : ∀ᶠ w : T × E in 𝓝 z, w.2∈ball z.2 (R/4) :=
    continuous_snd.continuousAt.tendsto.eventually (ball_mem_nhds z.2 (by positivity))
  filter_upwards [hparam,hspace,htu,hxb] with w hw hsp hwu hwb
  have hxΩ : w.2∈Ω := hball (ball_subset_ball (by linarith) hwb)
  have hsub : HarmonicOnNhd (fun x=>H w.1 x-H z.1 x) (ball z.2 R) := by
    intro x hx
    exact (hh w.1 hwu x (hball hx)).sub (hh z.1 hz.1 x (hball hx))
  have hm : ∀ x∈ball z.2 R, |H w.1 x-H z.1 x|≤‖F w.1-F z.1‖ := by
    intro x hx
    rw [he w.1 hwu ⟨x,subset_closure (hball hx)⟩,
      he z.1 hz.1 ⟨x,subset_closure (hball hx)⟩]
    exact (F w.1-F z.1).norm_coe_le_norm ⟨x,subset_closure (hball hx)⟩
  have hb := (hbound z.2 (fun x=>H w.1 x-H z.1 x) ‖F w.1-F z.1‖
    (norm_nonneg _) hsub hm w.2 (ball_subset_closedBall hwb)).2 j hj
  change ‖iteratedFDeriv ℝ j (H w.1-H z.1) w.2‖ ≤ C*‖F w.1-F z.1‖ at hb
  rw [iteratedFDeriv_sub_apply
    ((hh w.1 hwu w.2 hxΩ).1.of_le (by exact_mod_cast hj))
    ((hh z.1 hz.1 w.2 hxΩ).1.of_le (by exact_mod_cast hj))] at hb
  have hsmall : dist (iteratedFDeriv ℝ j (H w.1) w.2)
      (iteratedFDeriv ℝ j (H z.1) w.2)<ε/2 := by
    rw [dist_eq_norm]
    apply hb.trans_lt
    calc
      C*‖F w.1-F z.1‖ < C*(ε/(2*C)) := mul_lt_mul_of_pos_left hw hC
      _ = ε/2 := by field_simp
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- The nested Hessian has actual operator-norm joint continuity, obtained
from the harmonic second-jet estimate rather than postulated regularity. -/
theorem harmonic_family_hessian_joint_continuousOn
    {T : Type*} [TopologicalSpace T] {U : Set T} (hU : IsOpen U)
    {Ω : Set E} [CompactSpace (closure Ω)] (hΩ : IsOpen Ω)
    (F : T → C(closure Ω,ℝ)) (hF : ContinuousOn F U)
    (H : T → E → ℝ)
    (he : ∀ t ∈ U, ∀ x : closure Ω, H t x=F t x)
    (hh : ∀ t ∈ U, HarmonicOnNhd (H t) Ω) :
    ContinuousOn (fun z : T × E => fderiv ℝ (fderiv ℝ (H z.1)) z.2) (U ×ˢ Ω) := by
  have hc := harmonic_family_spatial_jet_joint_continuousOn hU hΩ F hF H he hh 2 (by omega)
  rw [continuousOn_clm_apply]
  intro v
  rw [continuousOn_clm_apply]
  intro w
  have heval := hc.eval (continuousOn_const :
    ContinuousOn (fun _ : T × E => ![v,w]) (U ×ˢ Ω))
  simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using heval

end RadialPower.ReducedC1
