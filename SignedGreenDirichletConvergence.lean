import SignedGreenLocalizedClassical
import SignedGreenCoreRemainder
import SignedGreenLinftyDirichlet
import SignedGreenPoissonAddition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual Dirichlet inverse of signed sources converges in C1 on every
closed target avoiding the finite concentration set, including its boundary
portion. Both the true solution and its actual within derivative are used. -/
theorem signed_dirichlet_C1_convergence {I : Type*} [Finite I]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hK : IsClosed K) (hKΩ : K⊆closure Ω)
    (ξ : I → E) (hξΩ : ∀i,ξ i∈Ω) (hξK : ∀i,ξ i∉K)
    (f P : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|)≤C)
    (hweak : ∀ψ : E → ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 0))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n=>(eLpNorm (f n) ∞ (volume.restrict (Ω\⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0))
    (hP : ∀n,IsH01Poisson Ω (f n) (P n))
    (hPc : ∀n,ContinuousOn (P n) (closure Ω)) :
    (∀n,ContDiffOn ℝ 1 (P n) (closure Ω) ∧ EqOn (P n) (fun _=>0) (frontier Ω)) ∧
      ∀ε>0,∀ᶠn in atTop,∀x∈K,|P n x|+‖fderivWithin ℝ (P n) (closure Ω) x‖<ε := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hfi (n : ℕ) : IntegrableOn (f n) Ω := MemLp.integrable (by simp) (hf n)
  obtain ⟨χ,hχ,hχc,hχΩ,hdis,_hχval,hrmem,hrt,_hone⟩ :=
    exists_original_domain_source_splitting hΩ hK ξ hξΩ hξK f hf hsmall
  let r := fun n x=>(1-χ x)*f n x
  obtain ⟨D,_hD,hsolve⟩ := linfty_dirichlet_C1 hΩ hb hgraph
  choose Q hQc hQp hQzero hQbound _hQunique using
    (fun n=>hsolve (r n) (hrmem n))
  let L := fun n x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f n y
  have hLc (n : ℕ) : ContDiffOn ℝ 1 (L n) (closure Ω) :=
    localized_canonicalGreen_contDiffOn hΩ hb hgraph χ hχ hχc hχΩ (hf n).1
      ENNReal.toReal_nonneg (memLp_top_ae_abs_bound (hf n))
  have hLp (n : ℕ) : IsH01Poisson Ω (fun y=>χ y*f n y) (L n) :=
    localized_canonicalGreen_isH01Poisson hΩ hb hgraph χ hχ hχc hχΩ (hf n).1
      ENNReal.toReal_nonneg (memLp_top_ae_abs_bound (hf n))
  have hsum (n : ℕ) : IsH01Poisson Ω (f n) (fun x=>L n x+Q n x) := by
    convert isH01Poisson_add hΩ (hLp n) (hQp n) using 1
    funext x
    dsimp [r]
    ring
  have he (n : ℕ) : EqOn (P n) (fun x=>L n x+Q n x) (closure Ω) :=
    continuous_dirichlet_representatives_unique hΩ hb (hP n) (hsum n)
      (hPc n) ((hLc n).continuousOn.add (hQc n).continuousOn)
  have hD (n : ℕ) (x : E) (hx : x∈closure Ω) :
      fderivWithin ℝ (P n) (closure Ω) x=
        fderivWithin ℝ (L n) (closure Ω) x+fderivWithin ℝ (Q n) (closure Ω) x := by
    rw [fderivWithin_congr (he n) (he n hx)]
    exact (((hLc n).differentiableOn (by norm_num) x hx).hasFDerivWithinAt.add
      ((hQc n).differentiableOn (by norm_num) x hx).hasFDerivWithinAt).fderivWithin
        (finite_C4_uniqueDiffOn_closure hΩ hb hgraph x hx)
  constructor
  · intro n
    refine ⟨((hLc n).add (hQc n)).congr (he n),?_⟩
    intro x hx
    rw [he n (frontier_subset_closure hx)]
    change L n x+Q n x=0
    rw [hQzero n hx]
    change (∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f n y)+0=0
    rw [localized_canonicalGreen_zero_frontier hΩ hb hgraph χ (f n) hx,add_zero]
  · intro ε hε
    have hLsmall := original_localized_green_value_gradient_uniform hΩ hb hgraph
      (hb.isCompact_closure.of_isClosed_subset hK hKΩ) hKΩ χ hχ hχΩ hdis f hfi
      (le_max_right C 0) (fun n=>(hmass n).trans (le_max_left C 0)) hweak (ε/2) (half_pos hε)
    have ht : Tendsto (fun n=>D*(eLpNorm (r n) ∞ (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hrt
    have hQsmall : ∀ᶠn in atTop,D*(eLpNorm (r n) ∞ (volume.restrict Ω)).toReal<ε/2 :=
      ht.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hLsmall,hQsmall] with n hn hqn
    intro x hx
    have hq := hQbound n x (hKΩ hx)
    have hl := hn x hx
    rw [he n (hKΩ hx),hD n x (hKΩ hx)]
    have hv := abs_add_le (L n x) (Q n x)
    have hd := norm_add_le (fderivWithin ℝ (L n) (closure Ω) x)
      (fderivWithin ℝ (Q n) (closure Ω) x)
    change |L n x|+‖fderivWithin ℝ (L n) (closure Ω) x‖<ε/2 at hl
    linarith

/-- A genuine sequence of uniquely determined C1 Dirichlet solutions exists;
the same sequence converges on every closed target away from the centers. -/
theorem exists_signed_dirichlet_C1_convergence {I : Type*} [Finite I]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (ξ : I → E) (hξΩ : ∀i,ξ i∈Ω)
    (f : ℕ → E → ℝ) (hf : ∀n,MemLp (f n) ∞ (volume.restrict Ω))
    {C : ℝ} (hmass : ∀n,(∫y in Ω,|f n y|)≤C)
    (hweak : ∀ψ : E → ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 0))
    (hsmall : ∀r : ℝ,0<r → Tendsto
      (fun n=>(eLpNorm (f n) ∞ (volume.restrict (Ω\⋃i,ball (ξ i) r))).toReal) atTop (𝓝 0)) :
    ∃P : ℕ → E → ℝ,
      (∀n,ContDiffOn ℝ 1 (P n) (closure Ω) ∧ IsH01Poisson Ω (f n) (P n) ∧
        EqOn (P n) (fun _=>0) (frontier Ω) ∧
        ∀Q : E → ℝ,IsH01Poisson Ω (f n) Q → Q =ᵐ[volume.restrict Ω] P n) ∧
      ∀K : Set E,IsClosed K → K⊆closure Ω → (∀i,ξ i∉K) →
        ∀ε>0,∀ᶠn in atTop,∀x∈K,|P n x|+‖fderivWithin ℝ (P n) (closure Ω) x‖<ε := by
  obtain ⟨_,_,hsolve⟩ := linfty_dirichlet_C1 hΩ hb hgraph
  choose P hPc hP hPzero _hPbound hPunique using (fun n=>hsolve (f n) (hf n))
  refine ⟨P,fun n=>⟨hPc n,hP n,hPzero n,hPunique n⟩,?_⟩
  intro K hK hKΩ hξK
  exact (signed_dirichlet_C1_convergence hΩ hb hgraph hK hKΩ ξ hξΩ hξK f P hf hmass
    hweak hsmall hP (fun n=>(hPc n).continuousOn)).2

end RadialPower.SignedGreen

