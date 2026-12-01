import AllPathSourceRobinLocalizedDirac
import AllPathSourceRobinCutoffAtom

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.SignedGreen RadialPower.MatchingGreen RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine zero-boundary solutions have the actual pole's boundary
gradient as uniform limit. The source Dirac limit and a vanishing cutoff
remainder are sufficient; the cutoff value at the pole is proved internally. -/
theorem boundary_gradient_dirac_of_residual_small {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    (f Q : ℕ→E→ℝ) (hfc : ∀n,ContinuousOn (f n) (closure Ω))
    (hf0 : ∀n,∀x∈Ω,0≤f n x) (hmass : ∀n,(∫y in Ω,f n y)=1)
    (hQ : ∀n,IsH01Poisson Ω (f n) (Q n)) (hQc : ∀n,ContinuousOn (Q n) (closure Ω))
    (a : E) (ha : a∈closure Ω)
    (hweak : ∀ψ : E→ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 (ψ a)))
    (M : ℕ→ℝ) (hM : Tendsto M atTop (𝓝 0))
    (hM0 : ∀ᶠn in atTop,0≤M n)
    (hbound : ∀ᶠn in atTop,∀ᵐy∂volume.restrict Ω,|(1-χ y)*f n y|≤M n) :
    ∀ε>0,∀ᶠn in atTop,∀x∈frontier Ω,
      ‖fderivWithin ℝ (Q n) (closure Ω) x-canonicalSpatialDerivative hΩ hb hg (x,a)‖<ε := by
  have hfi (n : ℕ) : IntegrableOn (f n) Ω :=
    ((hfc n).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hχa := cutoff_eq_one_at_dirac_of_residual hΩ hb χ hχ f hfi hmass a
    (hweak χ hχ.continuousOn) M hM hbound
  have hsep : Disjoint (frontier Ω) (tsupport χ) := by
    apply disjoint_left.mpr
    intro x hx ht
    exact (hΩ.frontier_eq ▸ hx).2 (hs ht)
  have hmass' (n : ℕ) : (∫y in Ω,|f n y|)≤1 := by
    have he : (∫y in Ω,|f n y|)=∫y in Ω,f n y := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro y hy
      exact abs_of_nonneg (hf0 n y hy)
    rw [he,hmass n]
  have hloc := localized_green_gradient_dirac_uniform hΩ hb hg
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    frontier_subset_closure χ hχ hs hsep f hfi (by norm_num : (0:ℝ)≤1) hmass' a ha hχa hweak
  obtain ⟨B,hB,hdec⟩ := cutoff_residual_decomposition hΩ hb hg
  intro ε hε
  have ht : Tendsto (fun n=>B*M n) atTop (𝓝 0) := by simpa using hM.const_mul B
  have hsmall := ht.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hloc (ε/2) (half_pos hε),hsmall,hM0,hbound] with n hn hsn hmn hbn
  obtain ⟨H,hHb⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hfc n)
  have hfmeas : AEStronglyMeasurable (f n) (volume.restrict Ω) :=
    ((hfc n).mono subset_closure).aestronglyMeasurable hΩ.measurableSet
  have hfb : ∀ᵐy∂volume.restrict Ω,|f n y|≤|H|+1 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have hh := hHb y (subset_closure hy)
    rw [Real.norm_eq_abs] at hh
    exact hh.trans ((le_abs_self H).trans (by linarith))
  obtain ⟨T,hTc,hTb,he⟩ := hdec χ hχ hc hs (f n) hfmeas (|H|+1) (by positivity)
    hfb (M n) hmn hbn (Q n) (hQ n) (hQc n)
  let P : E→ℝ := fun x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hg (x,y))*f n y
  have hPc : ContDiffOn ℝ 1 P (closure Ω) :=
    localized_canonicalGreen_contDiffOn hΩ hb hg χ hχ hc hs hfmeas (by positivity : 0≤|H|+1) hfb
  intro x hx
  have hxcl := frontier_subset_closure hx
  have hu := finite_C4_uniqueDiffOn_closure hΩ hb hg x hxcl
  have hd : fderivWithin ℝ (Q n) (closure Ω) x =
      fderivWithin ℝ P (closure Ω) x+fderivWithin ℝ T (closure Ω) x := by
    rw [fderivWithin_congr he (he hxcl)]
    exact ((hPc.differentiableOn (by norm_num) x hxcl).hasFDerivWithinAt.add
      (hTc.differentiableOn (by norm_num) x hxcl).hasFDerivWithinAt).fderivWithin hu
  have hTsmall : ‖fderivWithin ℝ T (closure Ω) x‖<ε/2 :=
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (hTb x hxcl)).trans_lt hsn
  rw [hd]
  have halg : fderivWithin ℝ P (closure Ω) x+fderivWithin ℝ T (closure Ω) x-
      canonicalSpatialDerivative hΩ hb hg (x,a)=
      (fderivWithin ℝ P (closure Ω) x-canonicalSpatialDerivative hΩ hb hg (x,a))+
        fderivWithin ℝ T (closure Ω) x := by abel
  rw [halg]
  exact (norm_add_le _ _).trans_lt (by linarith [hn x hx])

end PlanarPDE.AllPathSourceRobin
