import TransportTailChainRule
import TransportUniformProfileMoving
import FiniteTailOriginalUniform

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Transport

/-- The literal finite-power value tail along a moving initial datum and
radius. Both derivatives are derived from the actual IVP family. -/
theorem actual_moving_value_tail_hasDerivAt
    {p κ s : ℝ} (hp : 1 < p) (hq : 1 < κ*p)
    (hmove : FiniteMovingProfileProperty p (κ*p) s)
    (hcoeff : DifferentiableAt ℝ (finiteCoefficientMap (1/p) κ) s)
    (σ r : ℝ → ℝ) (σ' r' : ℝ)
    (hσ0 : σ 0 = s) (hσ : HasDerivAt σ σ' 0) (hr : HasDerivAt r r' 0)
    (hr0 : 0 < r 0) :
    HasDerivAt
      (fun t => (originalValueTailU (p,(κ,σ t)) (r t),
        originalValueTailV (p,(κ,σ t)) (r t)))
      (r' • (originalRadialTailU (p,(κ,s)) (r 0),
        originalRadialTailV (p,(κ,s)) (r 0)) +
        σ' • deriv (fun τ => (originalValueTailU (p,(κ,τ)) (r 0),
          originalValueTailV (p,(κ,τ)) (r 0))) s) 0 := by
  let a := fun τ => globalPowerSolution p (κ*p) τ hp hq
  let w := fun τ R => ((a τ).u R,(a τ).v R)
  let A := fun τ => (finiteCoefficientMap (1/p) κ τ).1
  let C := fun τ => (finiteCoefficientMap (1/p) κ τ).2
  have hrad : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ r t :=
    (hr.continuousAt.eventually (Ioi_mem_nhds hr0)).mono fun _ h => h.le
  have hw := hmove a σ r σ' r' hσ0 hσ hr hrad
  have ht := hmove a (fun t => t+s) (fun _ => r 0) 1 0 (by simp)
    ((hasDerivAt_id (0:ℝ)).add_const s) (hasDerivAt_const (0:ℝ) (r 0))
    (Filter.Eventually.of_forall fun _ => hr0.le)
  have hfixed : HasDerivAt (fun τ => w τ (r 0))
      (deriv (fun τ => w τ (r 0)) s) s := by
    have ht' : HasDerivAt (fun t => w (t+s) (r 0))
        (deriv (fun τ => w τ (r 0)) s) 0 := by
      simpa only [w,zero_add,zero_smul,one_smul] using ht
    have hh := ht'.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    simpa only [Function.comp_def,id_eq,sub_add_cancel,one_smul] using hh
  have hA : DifferentiableAt ℝ A (σ 0) := by simpa only [A,hσ0] using hcoeff.fst
  have hC : DifferentiableAt ℝ C (σ 0) := by simpa only [C,hσ0] using hcoeff.snd
  have hfixed' : HasDerivAt (fun τ => w τ (r 0))
      (deriv (fun τ => w τ (r 0)) (σ 0)) (σ 0) := by simpa only [hσ0] using hfixed
  have hh := moving_value_tail_hasDerivAt w A C σ r σ' r'
    (deriv (a (σ 0)).u (r 0),deriv (a (σ 0)).v (r 0))
    (deriv (fun τ => w τ (r 0)) (σ 0)) hσ hr hr0 hw hfixed' hA hC
  have hval (τ R : ℝ) : w τ R + Real.log R • A τ - C τ =
      (originalValueTailU (p,(κ,τ)) R,originalValueTailV (p,(κ,τ)) R) := by
    have hid := original_tail_maps_eq_actual p κ τ hp hq R
    have hc := finiteCoefficientMap_eq_power_named p κ τ hp hq
    simp only [w,A,C,hc,Prod.smul_mk,Prod.add_def,Prod.sub_def,smul_eq_mul]
    apply Prod.ext
    · exact (hid.1.trans (by dsimp [a]; ring)).symm
    · exact (hid.2.1.trans (by dsimp [a]; ring)).symm
  have hradial : (deriv (a s).u (r 0),deriv (a s).v (r 0)) +
      (r 0)⁻¹ • A s =
      (originalRadialTailU (p,(κ,s)) (r 0),originalRadialTailV (p,(κ,s)) (r 0)) := by
    have hid := original_tail_maps_eq_actual p κ s hp hq (r 0)
    have hc := finiteCoefficientMap_eq_power_named p κ s hp hq
    simp only [A,hc,Prod.smul_mk,Prod.add_def,smul_eq_mul]
    apply Prod.ext
    · exact (hid.2.2.1.trans (by dsimp [a]; ring)).symm
    · exact (hid.2.2.2.trans (by dsimp [a]; ring)).symm
  simp_rw [hval] at hh
  have hau : (a (σ 0)).u = (a s).u := congrArg (fun τ => (a τ).u) hσ0
  have hav : (a (σ 0)).v = (a s).v := congrArg (fun τ => (a τ).v) hσ0
  simpa only [hau,hav,hσ0,hradial] using hh

/-- One threshold works for all parameters and all differentiable curves;
the tail's parameter differentiability is not an input. -/
theorem ExpansionParameterInterval.uniform_actual_moving_value_tail
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
    ∀ σ r : ℝ → ℝ, ∀ σ' r' : ℝ,
      σ 0 = s → HasDerivAt σ σ' 0 → HasDerivAt r r' 0 → 0 < r 0 →
      HasDerivAt
        (fun t => (originalValueTailU (p,(κ,σ t)) (r t),
          originalValueTailV (p,(κ,σ t)) (r t)))
        (r' • (originalRadialTailU (p,(κ,s)) (r 0),
          originalRadialTailV (p,(κ,s)) (r 0)) +
          σ' • deriv (fun τ => (originalValueTailU (p,(κ,τ)) (r 0),
            originalValueTailV (p,(κ,τ)) (r 0))) s) 0 := by
  obtain ⟨P₀,hP₀,hmove⟩ := hJ.uniform_moving_profile hk₀
  obtain ⟨δ,C,hδ,_hC,hcoef⟩ := hJ.uniform_named_coefficient_C1_remainder hk₀
  obtain ⟨P₁,hP₁,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp κ hκ s hs σ r σ' r' hσ0 hσ hr hr0
  have hp₀ := (le_max_left P₀ P₁).trans hp
  have hp₁ := (le_max_right P₀ P₁).trans hp
  obtain ⟨hp1,hq1,hδp,_hqδ,_hstart⟩ := hcut p κ s hp₁ hκ.1 hs.1
  have hc := hcoef κ hκ s hs (1/p) ⟨one_div_pos.mpr (zero_lt_one.trans hp1),hδp⟩
  exact actual_moving_value_tail_hasDerivAt hp1 hq1 (hmove p hp₀ κ hκ s hs)
    hc.2.2.1 σ r σ' r' hσ0 hσ hr hr0

end RadialPower.Transport
