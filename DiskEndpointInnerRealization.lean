import DiskEndpointInnerFiniteParameter
import DiskPrescribedHeightRatio

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

/-- Exact-height existence already follows from the actual shooting IVT;
it realizes every H>=e without using any endpoint parameter existence. -/
theorem actual_exact_height_path {H : ℝ} (hH : Real.exp 1 ≤ H) :
    ∃z : ℕ → Exponents,
      Tendsto (fun n => exponentP (z n)) atTop atTop ∧
      Tendsto (fun n => exponentQ (z n)) atTop atTop ∧
      Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop ∧
      ∀n,centerN (z n)=H := by
  classical
  obtain ⟨P,hP,hex⟩ := PlanarPDE.DiskPrescribedHeight.actual_prescribed_height_exists hH
  let p := fun n : ℕ => P+(n:ℝ)
  have hpn (n : ℕ) : P ≤ p n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  choose q hq hheight using fun n : ℕ => hex (p n) (hpn n)
  have hp1 (n : ℕ) : 1 < p n := by linarith [hpn n]
  have hq1 (n : ℕ) : 1 < q n := (hp1 n).trans_le (hq n).1
  let z := fun n : ℕ => (⟨(p n,q n),hp1 n,hq1 n⟩ : Exponents)
  let S := fun n => selectedSolution (z n)
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono
    (fun n => show (n:ℝ) ≤ p n by dsimp [p]; linarith) tendsto_natCast_atTop_atTop
  have hqt : Tendsto q atTop atTop := tendsto_atTop_mono (fun n => (hq n).1) hp
  have hN (n : ℕ) : (S n).v 0=H := hheight n (S n)
  have hr := PlanarPDE.DiskPrescribedHeight.actual_exact_height_ratio_tendsto hH p q hp S
    (Eventually.of_forall fun n => (hq n).1) (Eventually.of_forall hN)
  refine ⟨z,hp,hqt,hr,?_⟩
  intro n
  simpa only [S,selectedSolution,selectedPlaneV,norm_zero,centerN] using hN n

/-- Every target endpoint mass 2e/H is attained by a unique positive
parameter; the proof uses a genuine exactly prescribed disk path. -/
theorem endpoint_parameter_exists_unique {H : ℝ} (hH : Real.exp 1 ≤ H) :
    ∃τ : ℝ,∃hτ : 0 < τ,
      EndpointRadial.massB (EndpointRadial.globalSolution τ hτ.le)=ENNReal.ofReal (2*Real.exp 1/H) ∧
      ∀σ : ℝ,∀hσ : 0 ≤ σ,
        EndpointRadial.massB (EndpointRadial.globalSolution σ hσ)=ENNReal.ofReal (2*Real.exp 1/H) →
        σ=τ := by
  obtain ⟨z,hp,hq,hr,hheight⟩ := actual_exact_height_path hH
  have hN : Tendsto (fun n => centerN (z n)) atTop (𝓝 H) := by
    simpa only [hheight] using (tendsto_const_nhds (x:=H) (f:=(atTop : Filter ℕ)))
  obtain ⟨τ,hτ,hm,_ht⟩ := actual_finite_parameter_limit z hp hq hr hN
  refine ⟨τ,hτ,hm,?_⟩
  intro σ hσ hs
  apply EndpointRadial.positive_finite_massB_injective
    (EndpointRadial.globalSolution σ hσ) (EndpointRadial.globalSolution τ hτ.le) hσ hτ.le
  · rw [hs]
    apply ENNReal.ofReal_pos.mpr
    exact div_pos (by positivity) ((Real.exp_pos 1).trans_le hH)
  · rw [hs]
    exact ENNReal.ofReal_ne_top
  · rw [hs,hm]

end DiskEndpointInner
