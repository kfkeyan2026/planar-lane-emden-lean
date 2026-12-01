import PaperGreenSections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear
open scoped Topology ENNReal
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)

theorem uniform_integral_kernel_bound (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closure D.region,
      IntegrableOn (fun y => K D hg (x,y)) D.region ∧
        (∫ y in D.region, |K D hg (x,y)|) ≤ C := by
  let : Fact (1 ≤ ENNReal.ofReal (1:ℝ)) := ⟨by norm_num⟩
  obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn
    (row_continuous D hg 1 le_rfl).continuousOn
  refine ⟨max M 0+1,by positivity,?_⟩
  intro x hx
  have hi : MemLp (fun y => K D hg (x,y)) 1 (volume.restrict D.region) := by
    simpa only [ENNReal.ofReal_one] using (uniform_rows D hg 1 le_rfl).memLp x
  refine ⟨memLp_one_iff_integrable.mp hi,?_⟩
  have hn : (∫ y in D.region, |K D hg (x,y)|)=‖row D hg 1 le_rfl x‖ := by
    have hh := L1.norm_eq_integral_norm (hi.toLp (fun y => K D hg (x,y)))
    have heq : (∫ y in D.region, ‖hi.toLp (fun y => K D hg (x,y)) y‖)=
        ∫ y in D.region, |K D hg (x,y)| := by
      apply integral_congr_ae
      filter_upwards [hi.coeFn_toLp] with y hy
      rw [hy,Real.norm_eq_abs]
    rw [heq] at hh
    rw [←hh]
    simp only [row,Lp.norm_toLp,ENNReal.ofReal_one]
  rw [hn]
  exact (hM x hx).trans (by linarith [le_max_left M 0])

theorem bounded_source_potential_estimate (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : P → ℝ,
      AEStronglyMeasurable f (volume.restrict D.region) → ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ y ∂volume.restrict D.region, |f y| ≤ M) →
      ∀ x ∈ closure D.region, |potential D hg f x| ≤ C*M := by
  obtain ⟨C,hC,hbound⟩ := uniform_integral_kernel_bound D hg
  refine ⟨C,hC,?_⟩
  intro f hf M hM hb x hx
  obtain ⟨hi,hK⟩ := hbound x hx
  have hprod : IntegrableOn (fun y => K D hg (x,y)*f y) D.region :=
    hi.mul_bdd hf (by simpa only [Real.norm_eq_abs] using hb)
  have hle : ∀ᵐ y ∂volume.restrict D.region,
      |K D hg (x,y)*f y| ≤ |K D hg (x,y)| * M := by
    filter_upwards [hb] with y hy
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  calc
    |potential D hg f x| ≤ ∫ y in D.region, |K D hg (x,y)*f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in D.region, |K D hg (x,y)| * M :=
      integral_mono_ae hprod.abs (hi.abs.mul_const M) hle
    _ = (∫ y in D.region, |K D hg (x,y)|)*M := integral_mul_const M _
    _ ≤ C*M := mul_le_mul_of_nonneg_right hK hM

theorem uniformly_small_source_potentials (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (f : ℕ → P → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict D.region))
    (hsmall : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ᵐ y ∂volume.restrict D.region, |f n y| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ closure D.region,
      |potential D hg (f n) x| < ε := by
  obtain ⟨C,hC,hbound⟩ := bounded_source_potential_estimate D hg
  intro ε hε
  have hδ : 0 < ε/(2*C) := div_pos hε (by positivity)
  filter_upwards [hsmall (ε/(2*C)) hδ] with n hn x hx
  have hb := hbound (f n) (hf n) (ε/(2*C)) hδ.le hn x hx
  have he : C*(ε/(2*C))=ε/2 := by field_simp
  exact hb.trans_lt (by rw [he]; linarith)

end PlanarArxiv.GreenOperator
