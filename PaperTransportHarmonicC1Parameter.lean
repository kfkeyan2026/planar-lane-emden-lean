import PaperTransportWeakC2Lifting
import PaperTransportC2HarmonicReplacement
import ProjectionWeakAlgebra

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Two spatial jets of the actual datum suffice for the true parameter
derivative of the same weak harmonic family, including its boundary gradient. -/
theorem harmonic_C1_parameter_derivative_of_two_jet_taylor
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x) :
    ∃ C : ℝ,0<C ∧ ∀ (F : ℝ → E → ℝ) (D : E → ℝ) (H : ℝ → E → ℝ) (t₀ : ℝ),
      (∀ t,ContDiff ℝ 2 (F t)) → ContDiff ℝ 2 D →
      (∀ t,IsWeakHarmonic Ω (H t)) →
      (∀ t,DeGiorgi.MemH01 (fun x => H t x-F t x) Ω) →
      (∀ t,ContDiffOn ℝ 1 (H t) (closure Ω)) →
      (∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ x∈closure Ω,∀ n:ℕ,n≤2 →
        ‖iteratedFDeriv ℝ n (F t-F t₀-(t-t₀) • D) x‖ ≤ ε*|t-t₀|) →
      ∃ HD : E → ℝ,IsWeakHarmonic Ω HD ∧
        DeGiorgi.MemH01 (fun x => HD x-D x) Ω ∧
        ContDiffOn ℝ 1 HD (closure Ω) ∧ EqOn HD D (frontier Ω) ∧
        (∀ M≥0,(∀ x∈closure Ω,∀ n:ℕ,n≤2 → ‖iteratedFDeriv ℝ n D x‖≤M) →
          ∀ x∈closure Ω,|HD x|+‖fderivWithin ℝ HD (closure Ω) x‖≤C*M) ∧
        ∀ x∈closure Ω,
          HasDerivAt (fun t => H t x) (HD x) t₀ ∧
          HasDerivAt (fun t => fderivWithin ℝ (H t) (closure Ω) x)
            (fderivWithin ℝ HD (closure Ω) x) t₀ := by
  obtain ⟨C,hC,hbound⟩ := weak_two_jet_harmonic_C1_bound hΩ hb hgraph
  refine ⟨C,hC,?_⟩
  intro F D H t₀ hF hD hHw hHt hH1 hTaylor
  obtain ⟨HD,hDw,hDt,hD1,hDb⟩ := C2_harmonic_replacement_exists hΩ hb hgraph hD
  refine ⟨HD,hDw,hDt,hD1,hDb,?_,?_⟩
  · intro M hM hj
    exact (hbound D hD M hM hj HD hDw hDt hD1.continuousOn).2
  · have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hgraph
    have hRbound : ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ x∈closure Ω,
        |H t x-H t₀ x-(t-t₀)*HD x| +
          ‖fderivWithin ℝ (H t) (closure Ω) x - fderivWithin ℝ (H t₀) (closure Ω) x -
            (t-t₀) • fderivWithin ℝ HD (closure Ω) x‖ ≤ ε*|t-t₀| := by
      intro ε hε
      filter_upwards [hTaylor (ε/C) (div_pos hε hC)] with t ht
      let f : E → ℝ := F t-F t₀-(t-t₀) • D
      let R : E → ℝ := H t-H t₀-(t-t₀) • HD
      have hf : ContDiff ℝ 2 f := ((hF t).sub (hF t₀)).sub (hD.const_smul (t-t₀))
      have hR1 : ContDiffOn ℝ 1 R (closure Ω) :=
        ((hH1 t).sub (hH1 t₀)).sub (hD1.const_smul (t-t₀))
      have hRw : IsWeakHarmonic Ω R := by
        have hh := ((hHw t).add hΩ ((hHw t₀).smul hΩ (-1))).add hΩ
          (hDw.smul hΩ (-(t-t₀)))
        change IsWeakHarmonic Ω (fun x => H t x-H t₀ x-(t-t₀)*HD x)
        simpa only [neg_mul,one_mul,
          sub_eq_add_neg] using hh
      have hRt : DeGiorgi.MemH01 (fun x => R x-f x) Ω := by
        have hh := ((hHt t).add ((hHt t₀).smul (-1))).add (hDt.smul (-(t-t₀)))
        convert hh using 1
        funext x
        dsimp only [R,f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        ring
      have hbR := (hbound f hf ((ε/C)*|t-t₀|)
        (mul_nonneg (div_pos hε hC).le (abs_nonneg _)) ht R hRw hRt hR1.continuousOn).2
      intro x hx
      have he : fderivWithin ℝ R (closure Ω) x =
          fderivWithin ℝ (H t) (closure Ω) x - fderivWithin ℝ (H t₀) (closure Ω) x -
            (t-t₀) • fderivWithin ℝ HD (closure Ω) x := by
        have hdt := ((hH1 t).differentiableOn (by norm_num) x hx).hasFDerivWithinAt
        have hd0 := ((hH1 t₀).differentiableOn (by norm_num) x hx).hasFDerivWithinAt
        have hdD := (hD1.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
        exact ((hdt.sub hd0).sub (hdD.const_smul (t-t₀))).fderivWithin (hUD x hx)
      have hbr := hbR x hx
      rw [he] at hbr
      have hcscale : C*((ε/C)*|t-t₀|)=ε*|t-t₀| := by field_simp [hC.ne']
      simpa only [R,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hcscale] using hbr
    intro x hx
    constructor
    · rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [hRbound ε hε] with t ht
      have hh := (le_add_of_nonneg_right (norm_nonneg _)).trans (ht x hx)
      simpa only [Real.norm_eq_abs,smul_eq_mul] using hh
    · rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [hRbound ε hε] with t ht
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (by
        simpa only [Real.norm_eq_abs] using ht x hx)

end PlanarArxiv.Construction
