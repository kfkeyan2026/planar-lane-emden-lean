import LinearActualGramLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell

def actualFiniteGramEntry (p κ t ell : ℝ)
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p))
    (χ : ℝ → ℝ) (i j : Fin 2) : ℝ :=
  ∫ x : GramPlane, (χ (Real.exp (-(p*concentrationRate κ+ell))*‖x‖))^2 *
    finiteTranslationGramEntry a (amplitudeU p (κ*p) (p*concentrationRate κ+ell)/κ)
      (amplitudeV p (κ*p) (p*concentrationRate κ+ell)) i j x

/-- A genuine common large-p threshold for all actual finite solutions and
all ratios/offsets in the fixed compact parameter set. -/
theorem actual_finite_gram_uniform_entry {k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1) {B : ℝ} (hB : ∀ r, |χ r| ≤ B)
    (i j : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ t ell : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      |t| ≤ E → |ell| ≤ E →
      ∀ a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p),
      |actualFiniteGramEntry p κ t ell a χ i j-
        (if i=j then canonicalTranslationGram κ else 0)| ≤ ε := by
  classical
  by_contra hfail
  push Not at hfail
  have hchoose (n : ℕ) := hfail ((n:ℝ)+1) (by positivity)
  choose p κ t ell hp hκ ht hell a hbad using hchoose
  have hpinfty : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun n => hp n)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨κ₀,hκ₀,φ,hφ,hκlim⟩ := isCompact_Icc.tendsto_subseq hκ
  have hκpos : 0 < κ₀ := hk₀.trans_le hκ₀.1
  have hplim := hpinfty.comp hφ.tendsto_atTop
  have hlim := actual_finite_gram_tendsto hk₀ hk hE hplim hκlim
    (fun n => hκ (φ n)) (fun n => ht (φ n)) (fun n => hell (φ n)) hκpos
    (fun n => a (φ n)) hχ hχ0 hB i j
  have hg : Tendsto (fun n => if i=j then canonicalTranslationGram (κ (φ n)) else 0) atTop
      (𝓝 (if i=j then canonicalTranslationGram κ₀ else 0)) := by
    split_ifs
    · exact (canonicalTranslationGram_continuousAt hκpos).tendsto.comp hκlim
    · exact tendsto_const_nhds
  have hd : Tendsto (fun n => |actualFiniteGramEntry (p (φ n)) (κ (φ n))
      (t (φ n)) (ell (φ n)) (a (φ n)) χ i j-
      (if i=j then canonicalTranslationGram (κ (φ n)) else 0)|) atTop (𝓝 (0:ℝ)) := by
    simpa only [actualFiniteGramEntry,Function.comp_def,sub_self,abs_zero] using (hlim.sub hg).abs
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hbad (φ n)).le) hn

end RadialPower.LinearInverse
