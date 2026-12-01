import LinearSimultaneousSmoothApprox
import LinearBoundedEvenLp
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace RadialPower.ProjectedLinear.SmoothLp
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [μ.Regular]

theorem bounded_simultaneous_continuous_approx (n : ℕ) (hn : 1 ≤ n)
    {f : X → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hfb : ∀ᵐ x ∂μ, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, HasCompactSupport g ∧ Continuous g ∧
      eLpNorm (f-g) 2 μ ≤ ENNReal.ofReal ε ∧
      eLpNorm (f-g) (2*n : ℕ) μ ≤ ENNReal.ofReal ε := by
  have hchoice (k : ℕ) := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    (by positivity : ENNReal.ofReal (1/((k:ℝ)+1)) ≠ 0)
  choose g hgc hge hgC hgm using hchoice
  let v : ℕ → X → ℝ := fun k x => boundedClip B hB (g k x)
  have hvC (k : ℕ) : Continuous (v k) := (boundedClip_continuous B hB).comp (hgC k)
  have hvc (k : ℕ) : HasCompactSupport (v k) := boundedClip_compact hB (hgc k)
  have hsmall (k : ℕ) : eLpNorm (f-v k) 2 μ ≤ ENNReal.ofReal (1/((k:ℝ)+1)) := by
    apply le_trans (eLpNorm_mono_ae ?_) (hge k)
    filter_upwards [hfb] with x hx
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    simpa only [v, abs_sub_comm] using boundedClip_error_le hB (g := g k x) hx
  have ht2 : Tendsto (fun k => eLpNorm (f-v k) 2 μ) atTop (𝓝 0) := by
    have he : Tendsto (fun k : ℕ => ENNReal.ofReal (1/((k:ℝ)+1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le) hsmall
  have hbnd (k : ℕ) : ∀ᵐ x ∂μ, ‖(f-v k) x‖ ≤ 2*B := by
    filter_upwards [hfb] with x hx
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    calc
      |f x-v k x| ≤ |f x|+|v k x| := abs_sub _ _
      _ ≤ B+B := add_le_add hx (boundedClip_abs_le B hB _)
      _ = _ := by ring
  have htp := tendsto_eLpNorm_even_of_bounded μ (fun k => f-v k) n hn (2*B) (by positivity) hbnd ht2
  have hepos : (0:ℝ≥0∞) < ENNReal.ofReal ε := by positivity
  obtain ⟨k,hk2,hkp⟩ := ((ht2.eventually (gt_mem_nhds hepos)).and (htp.eventually (gt_mem_nhds hepos))).exists
  exact ⟨v k,hvc k,hvC k,hk2.le,hkp.le⟩

theorem bounded_simultaneous_smooth_approx (n : ℕ) (hn : 1 ≤ n)
    {f : X → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hfb : ∀ᵐ x ∂μ, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : compactSmoothSubmodule X,
      eLpNorm (f-(g:X→ℝ)) 2 μ ≤ ENNReal.ofReal ε ∧
      eLpNorm (f-(g:X→ℝ)) (2*n : ℕ) μ ≤ ENNReal.ofReal ε := by
  obtain ⟨g,hgc,hgC,hg2,hgp⟩ := bounded_simultaneous_continuous_approx μ n hn hf hB hfb (half_pos hε)
  obtain ⟨v,hv2,hvp⟩ := continuous_compact_simultaneous_smooth μ
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (ENNReal.natCast_ne_top (2*n)) hgc hgC (half_pos hε)
  have he : f-(v:X→ℝ) = (f-g)+(g-(v:X→ℝ)) := by funext x; simp
  have hsum (r : ℝ≥0∞) (hr : 1 ≤ r)
      (h1 : eLpNorm (f-g) r μ ≤ ENNReal.ofReal (ε/2))
      (h2 : eLpNorm (g-(v:X→ℝ)) r μ ≤ ENNReal.ofReal (ε/2)) :
      eLpNorm (f-(v:X→ℝ)) r μ ≤ ENNReal.ofReal ε := by
    rw [he]
    exact (eLpNorm_add_le (hf.1.sub hgC.aestronglyMeasurable)
      (hgC.aestronglyMeasurable.sub v.property.2.continuous.aestronglyMeasurable) hr).trans
      ((add_le_add h1 h2).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]))
  exact ⟨v,hsum 2 (by norm_num) hg2 hv2,hsum (2*n : ℕ) (by exact_mod_cast (show 1 ≤ 2*n by omega)) hgp hvp⟩

end RadialPower.ProjectedLinear.SmoothLp
