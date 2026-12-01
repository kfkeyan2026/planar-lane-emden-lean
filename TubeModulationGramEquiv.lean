import LinearCanonicalTranslationGram
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace RadialPower.TubeModulation
open LinearInverse

def scalarCoordinateEquiv {ι:Type*} [Fintype ι] (g:ℝ) (hg:g≠0) :
    (ι→ℝ)≃L[ℝ](ι→ℝ) := (LinearEquiv.smulOfNeZero ℝ (ι→ℝ) g hg).toContinuousLinearEquiv

theorem scalarCoordinateEquiv_toCLM {ι:Type*} [Fintype ι] (g:ℝ) (hg:g≠0) :
    (scalarCoordinateEquiv (ι:=ι) g hg).toContinuousLinearMap=g • ContinuousLinearMap.id ℝ (ι→ℝ) := by
  ext x μ
  rfl

theorem scalarCoordinateEquiv_inverse_bound {ι:Type*} [Fintype ι]
    {g c:ℝ} (hc:0<c) (hcg:c≤|g|) (hg:g≠0) :
    ‖(scalarCoordinateEquiv (ι:=ι) g hg).symm.toContinuousLinearMap‖≤c⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖g⁻¹ • x‖≤c⁻¹*‖x‖
  rw [norm_smul,Real.norm_eq_abs,abs_inv]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (inv_le_inv₀ (hc.trans_le hcg) hc).mpr hcg

/-- Both the actual scalar inverse margin and an upper bound are uniform
on the original compact positive kappa interval. -/
theorem canonical_gram_uniform_equiv {ι:Type*} [Fintype ι]
    {k₀ k₁:ℝ} (hk₀:0<k₀) :
    ∃B G:ℝ,0<B ∧0<G ∧∀κ∈Icc k₀ k₁,
      |canonicalTranslationGram κ|≤G ∧
      ∃L:(ι→ℝ)≃L[ℝ](ι→ℝ),
        L.toContinuousLinearMap=canonicalTranslationGram κ • ContinuousLinearMap.id ℝ (ι→ℝ) ∧
        ‖L.symm.toContinuousLinearMap‖≤B := by
  obtain ⟨c,hc,hgap⟩:=canonicalTranslationGram_compact_gap isCompact_Icc
    (fun κ hκ=>hk₀.trans_le hκ.1)
  obtain ⟨G,hG⟩:=isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn canonicalTranslationGram (Icc k₀ k₁) from
      fun κ hκ=>(canonicalTranslationGram_continuousAt (hk₀.trans_le hκ.1)).continuousWithinAt)
  refine ⟨c⁻¹,|G|+1,by positivity,by positivity,?_⟩
  intro κ hκ
  have hg:canonicalTranslationGram κ<0:=lt_of_le_of_lt (hgap κ hκ) (by linarith)
  have hcg:c≤|canonicalTranslationGram κ|:=by rw [abs_of_neg hg]; linarith [hgap κ hκ]
  refine ⟨?_,scalarCoordinateEquiv _ hg.ne,scalarCoordinateEquiv_toCLM _ hg.ne,?_⟩
  · have hb:=hG κ hκ
    rw [Real.norm_eq_abs] at hb
    linarith [le_abs_self G]
  · exact scalarCoordinateEquiv_inverse_bound hc hcg hg.ne

end RadialPower.TubeModulation
