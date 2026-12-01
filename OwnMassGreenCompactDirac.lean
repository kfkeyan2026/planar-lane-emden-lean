import AllPathSourceRobinBoundaryFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.OwnMassGreen
open AllPathSourceRobin
open RadialPower.SignedGreen RadialPower.MatchingGreen RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem localized_green_value_dirac_uniform {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K⊆closure Ω)
    (χ : Plane→ℝ) (hχ : Continuous χ) (hs : tsupport χ⊆Ω) (hsep : Disjoint K (tsupport χ))
    (f : ℕ→Plane→ℝ) (hf : ∀n,IntegrableOn (f n) Ω)
    {C : ℝ} (hC : 0≤C) (hmass : ∀n,(∫y in Ω,|f n y|)≤C)
    (a : Plane) (ha : a∈closure Ω) (hχa : χ a=1)
    (hweak : ∀ψ : Plane→ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 (ψ a))) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      |(∫y in Ω,(χ y*canonicalGreen hΩ hb hg (x,y))*f n y)-canonicalGreen hΩ hb hg (x,a)|<ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hf' (n : ℕ) := (closedDomain_integrable_iff Ω (f n)).mpr (hf n)
  have hm' (n : ℕ) : (∫y : closure Ω,|f n y|∂closedDomainMeasure Ω)≤C := by
    rw [closedDomain_integral Ω (fun y=>|f n y|)]
    exact hmass n
  intro ε hε
  have hu := dirac_kernel_integrals_uniform (closedDomainMeasure Ω)
    (fun n y=>f n y) hf' ⟨a,ha⟩ hC hm' (closedDomain_dirac_weak_tests f a ha hweak) _
    (localized_canonicalGreen_continuous hΩ hb hg hK χ hχ hs hsep) ε hε
  filter_upwards [hu] with n hn x hx
  have hh := hn ⟨x,hx⟩
  rw [closedDomain_integral Ω (fun y=>(χ y*canonicalGreen hΩ hb hg (x,y))*f n y)] at hh
  simpa only [hχa,one_mul] using hh

/-- Same-source Green decomposition gives genuine compact C1 convergence,
including the closure derivative. The residual C1 estimate is solved by
the actual Dirichlet inverse and no derivative convergence is assumed. -/
theorem compact_C1_dirac_of_residual_small {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K⊆closure Ω)
    (χ : Plane→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ⊆Ω) (hsep : Disjoint K (tsupport χ))
    (f Q : ℕ→Plane→ℝ) (hfc : ∀n,ContinuousOn (f n) (closure Ω))
    (hf0 : ∀n,∀x∈Ω,0≤f n x) (hmass : ∀n,(∫y in Ω,f n y)=1)
    (hQ : ∀n,IsH01Poisson Ω (f n) (Q n)) (hQc : ∀n,ContinuousOn (Q n) (closure Ω))
    (a : Plane) (ha : a∈closure Ω) (hχa : χ a=1)
    (hweak : ∀ψ : Plane→ℝ,ContinuousOn ψ (closure Ω) →
      Tendsto (fun n=>∫y in Ω,ψ y*f n y) atTop (𝓝 (ψ a)))
    (M : ℕ→ℝ) (hM : Tendsto M atTop (𝓝 0))
    (hM0 : ∀ᶠn in atTop,0≤M n)
    (hbound : ∀ᶠn in atTop,∀ᵐy∂volume.restrict Ω,|(1-χ y)*f n y|≤M n) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      |Q n x-canonicalGreen hΩ hb hg (x,a)|+
      ‖fderivWithin ℝ (Q n) (closure Ω) x-canonicalSpatialDerivative hΩ hb hg (x,a)‖<ε := by
  have hfi (n : ℕ) : IntegrableOn (f n) Ω :=
    ((hfc n).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hmass' (n : ℕ) : (∫y in Ω,|f n y|)≤1 := by
    have he : (∫y in Ω,|f n y|)=∫y in Ω,f n y := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro y hy
      exact abs_of_nonneg (hf0 n y hy)
    rw [he,hmass n]
  have hlocV := localized_green_value_dirac_uniform hΩ hb hg hKc hK χ hχ hs hsep f hfi
    (by norm_num : (0:ℝ)≤1) hmass' a ha hχa hweak
  have hlocD := localized_green_gradient_dirac_uniform hΩ hb hg hKc hK χ hχ hs hsep f hfi
    (by norm_num : (0:ℝ)≤1) hmass' a ha hχa hweak
  obtain ⟨B,_hB,hdec⟩ := cutoff_residual_decomposition hΩ hb hg
  intro ε hε
  have ht : Tendsto (fun n=>B*M n) atTop (𝓝 0) := by simpa using hM.const_mul B
  filter_upwards [hlocV (ε/4) (by positivity),hlocD (ε/4) (by positivity),
    ht.eventually (gt_mem_nhds (half_pos hε)),hM0,hbound] with n hnv hnd hsn hmn hbn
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
  let P : Plane→ℝ := fun x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hg (x,y))*f n y
  have hPc : ContDiffOn ℝ 1 P (closure Ω) :=
    localized_canonicalGreen_contDiffOn hΩ hb hg χ hχ hc hs hfmeas (by positivity : 0≤|H|+1) hfb
  intro x hx
  have hxcl := hK hx
  have hd : fderivWithin ℝ (Q n) (closure Ω) x =
      fderivWithin ℝ P (closure Ω) x+fderivWithin ℝ T (closure Ω) x := by
    rw [fderivWithin_congr he (he hxcl)]
    exact ((hPc.differentiableOn (by norm_num) x hxcl).hasFDerivWithinAt.add
      (hTc.differentiableOn (by norm_num) x hxcl).hasFDerivWithinAt).fderivWithin
        (finite_C4_uniqueDiffOn_closure hΩ hb hg x hxcl)
  have hval : |Q n x-canonicalGreen hΩ hb hg (x,a)|≤
      |P x-canonicalGreen hΩ hb hg (x,a)|+|T x| := by
    rw [he hxcl]
    change |P x+T x-canonicalGreen hΩ hb hg (x,a)|≤_
    have halg : P x+T x-canonicalGreen hΩ hb hg (x,a)=(P x-canonicalGreen hΩ hb hg (x,a))+T x := by ring
    rw [halg]
    exact abs_add_le _ _
  have hder : ‖fderivWithin ℝ (Q n) (closure Ω) x-canonicalSpatialDerivative hΩ hb hg (x,a)‖≤
      ‖fderivWithin ℝ P (closure Ω) x-canonicalSpatialDerivative hΩ hb hg (x,a)‖+
        ‖fderivWithin ℝ T (closure Ω) x‖ := by
    rw [hd]
    have heq : fderivWithin ℝ P (closure Ω) x+fderivWithin ℝ T (closure Ω) x-
        canonicalSpatialDerivative hΩ hb hg (x,a)=
        (fderivWithin ℝ P (closure Ω) x-canonicalSpatialDerivative hΩ hb hg (x,a))+
          fderivWithin ℝ T (closure Ω) x := by abel
    rw [heq]
    exact norm_add_le _ _
  have hbT := (hTb x hxcl).trans_lt hsn
  have hv := hnv x hx
  have hD := hnd x hx
  change |P x-canonicalGreen hΩ hb hg (x,a)|<ε/4 at hv
  change ‖fderivWithin ℝ P (closure Ω) x-canonicalSpatialDerivative hΩ hb hg (x,a)‖<ε/4 at hD
  linarith

end PlanarPDE.OwnMassGreen
