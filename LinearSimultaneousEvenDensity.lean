import LinearBoundedSimultaneousApprox
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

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

/-- One compact smooth function approximates the same datum in both actual
Lp norms. No finite total measure or bounded datum is required. -/
theorem simultaneous_smooth_even_approx (n : ℕ) (hn : 1 ≤ n)
    {f : X → ℝ} (hf2 : MemLp f 2 μ) (hfp : MemLp f (2*n : ℕ) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : compactSmoothSubmodule X,
      eLpNorm (f-(g:X→ℝ)) 2 μ ≤ ENNReal.ofReal ε ∧
      eLpNorm (f-(g:X→ℝ)) (2*n : ℕ) μ ≤ ENNReal.ofReal ε := by
  let f' := hf2.1.mk f
  have heq : f =ᵐ[μ] f' := hf2.1.ae_eq_mk
  have hf2' : MemLp f' 2 μ := hf2.ae_eq heq
  have hfp' : MemLp f' (2*n : ℕ) μ := hfp.ae_eq heq
  have hfm : Measurable f' := hf2.1.measurable_mk
  let s : ℕ → SimpleFunc X ℝ := SimpleFunc.approxOn f' hfm (range f' ∪ {0}) 0 (by simp)
  have ht2 := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hfm hf2'.2
  have htp := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm
    (ENNReal.natCast_ne_top (2*n)) hfm hfp'.2
  have hep : (0:ℝ≥0∞) < ENNReal.ofReal (ε/2) := by positivity
  obtain ⟨k,hk2,hkp⟩ := ((ht2.eventually (gt_mem_nhds hep)).and
    (htp.eventually (gt_mem_nhds hep))).exists
  have hs2 : MemLp (s k) 2 μ := SimpleFunc.memLp_approxOn_range hfm hf2' k
  let B : ℝ := ∑ r ∈ (s k).range, |r|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsb (x : X) : |s k x| ≤ B :=
    Finset.single_le_sum (fun r _ => abs_nonneg r) ((s k).mem_range_self x)
  obtain ⟨g,hg2,hgp⟩ := bounded_simultaneous_smooth_approx μ n hn hs2 hB
    (Filter.Eventually.of_forall hsb) (half_pos hε)
  have hmeq (r : ℝ≥0∞) : eLpNorm (f-(g:X→ℝ)) r μ =
      eLpNorm (f'-(g:X→ℝ)) r μ := by
    apply eLpNorm_congr_ae
    filter_upwards [heq] with x hx using congrArg (fun y => y-(g:X→ℝ) x) hx
  have hsum (r : ℝ≥0∞) (hr : 1 ≤ r)
      (hk : eLpNorm ((s k : X→ℝ)-f') r μ < ENNReal.ofReal (ε/2))
      (hg : eLpNorm ((s k : X→ℝ)-(g:X→ℝ)) r μ ≤ ENNReal.ofReal (ε/2)) :
      eLpNorm (f-(g:X→ℝ)) r μ ≤ ENNReal.ofReal ε := by
    rw [hmeq]
    have he : f'-(g:X→ℝ) = (f'-(s k : X→ℝ))+((s k : X→ℝ)-(g:X→ℝ)) := by
      funext x; simp
    rw [he]
    have hk' : eLpNorm (f'-(s k : X→ℝ)) r μ ≤ ENNReal.ofReal (ε/2) := by
      rw [← eLpNorm_neg, neg_sub]
      exact hk.le
    exact (eLpNorm_add_le (hf2'.1.sub (s k).aestronglyMeasurable)
      ((s k).aestronglyMeasurable.sub g.property.2.continuous.aestronglyMeasurable) hr).trans
      ((add_le_add hk' hg).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]))
  exact ⟨g,hsum 2 (by norm_num) hk2 hg2,
    hsum (2*n : ℕ) (by exact_mod_cast (show 1 ≤ 2*n by omega)) hkp hgp⟩

/-- The two quotient-space limits use exactly the same smooth sequence. -/
theorem simultaneous_smooth_even_sequence (n : ℕ) (hn : 1 ≤ n)
    [Fact (1 ≤ ((2*n : ℕ):ℝ≥0∞))]
    {f : X → ℝ} (hf2 : MemLp f 2 μ) (hfp : MemLp f (2*n : ℕ) μ) :
    ∃ g : ℕ → compactSmoothSubmodule X,
      Tendsto (fun k => compactSmoothToLp μ 2 (g k)) atTop (𝓝 (hf2.toLp f)) ∧
      Tendsto (fun k => compactSmoothToLp μ (2*n : ℕ) (g k)) atTop (𝓝 (hfp.toLp f)) := by
  have hex (k : ℕ) := simultaneous_smooth_even_approx μ n hn hf2 hfp
    (by positivity : 0 < 1/((k:ℝ)+1))
  choose g hg2 hgp using hex
  have he : Tendsto (fun k : ℕ => ENNReal.ofReal (1/((k:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht (r : ℝ≥0∞) [Fact (1 ≤ r)] (hf : MemLp f r μ)
      (hg : ∀ k, eLpNorm (f-(g k:X→ℝ)) r μ ≤ ENNReal.ofReal (1/((k:ℝ)+1))) :
      Tendsto (fun k => compactSmoothToLp μ r (g k)) atTop (𝓝 (hf.toLp f)) := by
    change Tendsto (fun k => (compactSmooth_memLp μ r (g k)).toLp (g k:X→ℝ)) _ _
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le)
    intro k
    dsimp only
    rw [← eLpNorm_neg, neg_sub]
    exact hg k
  exact ⟨g,ht 2 hf2 hg2,ht (2*n : ℕ) hfp hgp⟩

end RadialPower.ProjectedLinear.SmoothLp
