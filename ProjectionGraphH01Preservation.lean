import ProjectionGraphH01Pullback
import ProjectionH01Closure
import ProjectionGraphCompactTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

/-- Genuine zero-boundary Sobolev transport through a finite C1 graph. The
composed C1 compact approximants are mollified, and the resulting literal H01
predicate is closed under the actual function and weak-gradient L2 limits. -/
theorem h01_graph_pullback_memH01 {Ω : Set EuclideanPlane}
    (hΩ : IsOpen Ω) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {K : ℝ} (hK : ∀ x ∈ euclideanGraphLift ψ ⁻¹' Ω, |deriv ψ (x 0)| ≤ K)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω) :
    DeGiorgi.MemH01 (u ∘ euclideanGraphLift ψ) (euclideanGraphLift ψ ⁻¹' Ω) := by
  obtain ⟨humem,hw,φ,hφsmooth,hφcpt,hφsub,hφfun,hφgrad⟩ := hu
  let F := euclideanGraphLift ψ
  let S := F ⁻¹' Ω
  let μ := volume.restrict S
  let c : EuclideanPlane → ℝ := fun x => deriv ψ (x 0)
  have hS : IsOpen S := hΩ.preimage (euclideanGraphLift_contDiff hψ).continuous
  have hmp : MeasurePreserving F μ (volume.restrict Ω) :=
    euclideanGraphLift_restrict_measurePreserving hψ hΩ.measurableSet
  have hc : AEStronglyMeasurable c μ :=
    (hψ.continuous_deriv_one.comp (EuclideanSpace.proj 0).continuous).aestronglyMeasurable
  have hcbound : ∀ᵐ x ∂μ, |c x| ≤ K := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hK x hx
  have hpull : MemLp (u ∘ F) 2 μ := humem.1.comp_measurePreserving hmp
  have hG (i : Fin 2) : MemLp (fun x => hw.weakGrad (F x) i) 2 μ :=
    (hw.weakGrad_component_memLp i).comp_measurePreserving hmp
  have htarget (i : Fin 2) : MemLp (fun x => euclideanPullbackGradient ψ hw.weakGrad x i) 2 μ := by
    fin_cases i
    · exact (hG 0).add (bounded_multiplier_memLp hc hcbound (hG 1))
    · exact hG 1
  let hφtest : ∀ n : ℕ, DeGiorgi.IsSmoothTestOn Ω (φ n) :=
    fun n => ⟨hφsmooth n,hφcpt n,hφsub n⟩
  let hwφ : ∀ n : ℕ, DeGiorgi.MemW1pWitness 2 (φ n) Ω :=
    fun n => DeGiorgi.smoothTestWitness hΩ (hφtest n)
  let H : ℕ → EuclideanPlane → EuclideanPlane :=
    fun n => euclideanPullbackGradient ψ (hwφ n).weakGrad
  have hφpull (n : ℕ) : ContDiff ℝ 1 (φ n ∘ F) :=
    ((hφsmooth n).of_le (by norm_cast)).comp (euclideanGraphLift_contDiff hψ)
  have hclass (n : ℕ) (i : Fin 2) :
      (fun x => fderiv ℝ (φ n ∘ F) x (EuclideanSpace.single i 1)) = (fun x => H n x i) := by
    funext x
    have he := euclideanGraphLift_fderiv_partials
      (hψ.differentiable one_ne_zero (x 0))
      ((hφsmooth n).differentiable (by simp) (F x))
    fin_cases i
    · exact he.1
    · exact he.2
  have hweak (n : ℕ) (i : Fin 2) :
      DeGiorgi.HasWeakPartialDeriv i (fun x => H n x i) (φ n ∘ F) S := by
    rw [←hclass n i]
    exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hS (hφpull n)
  have hfunmem (n : ℕ) : MemLp (fun x => φ n (F x)-u (F x)) 2 μ :=
    ((hwφ n).memLp.sub humem.1).comp_measurePreserving hmp
  have hfunlim : Tendsto (fun n => eLpNorm (fun x => φ n (F x)-u (F x)) 2 μ) atTop (𝓝 0) := by
    convert hφfun using 1
    funext n
    have htransport := eLpNorm_comp_measurePreserving (p := 2)
      ((hwφ n).memLp.sub humem.1).aestronglyMeasurable hmp
    have hsubφ : φ n - u = (fun x => φ n x-u x) := rfl
    rw [hsubφ] at htransport
    simpa only [Function.comp_def] using htransport
  let dG : ℕ → Fin 2 → EuclideanPlane → ℝ :=
    fun n i x => (hwφ n).weakGrad (F x) i-hw.weakGrad (F x) i
  have hdGmem (n : ℕ) (i : Fin 2) : MemLp (dG n i) 2 μ :=
    (((hwφ n).weakGrad_component_memLp i).sub (hw.weakGrad_component_memLp i)).comp_measurePreserving hmp
  have hdGlim (i : Fin 2) : Tendsto (fun n => eLpNorm (dG n i) 2 μ) atTop (𝓝 0) := by
    have hgradφ (n : ℕ) :
        (fun x => (hwφ n).weakGrad x i - hw.weakGrad x i) =
        (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-hw.weakGrad x i) := rfl
    have he (n : ℕ) : eLpNorm (dG n i) 2 μ =
        eLpNorm (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-hw.weakGrad x i)
          2 (volume.restrict Ω) := by
      have htransport := eLpNorm_comp_measurePreserving (p := 2)
        (((hwφ n).weakGrad_component_memLp i).sub (hw.weakGrad_component_memLp i)).aestronglyMeasurable hmp
      change eLpNorm (dG n i) 2 μ =
        eLpNorm (fun x => (hwφ n).weakGrad x i-hw.weakGrad x i) 2 (volume.restrict Ω) at htransport
      rw [hgradφ n] at htransport
      exact htransport
    simpa only [he] using hφgrad i
  have hdiff0 (n : ℕ) :
      (fun x => H n x 0-euclideanPullbackGradient ψ hw.weakGrad x 0) =
        (fun x => dG n 0 x+c x*dG n 1 x) := by
    funext x
    change ((hwφ n).weakGrad (F x) 0+c x*(hwφ n).weakGrad (F x) 1)-
      (hw.weakGrad (F x) 0+c x*hw.weakGrad (F x) 1) = _
    dsimp only [dG]
    ring
  have hdiff1 (n : ℕ) :
      (fun x => H n x 1-euclideanPullbackGradient ψ hw.weakGrad x 1) = dG n 1 := rfl
  have hgradmem (n : ℕ) (i : Fin 2) :
      MemLp (fun x => H n x i-euclideanPullbackGradient ψ hw.weakGrad x i) 2 μ := by
    fin_cases i
    · change MemLp (fun x => H n x 0-euclideanPullbackGradient ψ hw.weakGrad x 0) 2 μ
      rw [hdiff0 n]
      exact (hdGmem n 0).add (bounded_multiplier_memLp hc hcbound (hdGmem n 1))
    · exact hdGmem n 1
  have hgradlim (i : Fin 2) : Tendsto
      (fun n => eLpNorm (fun x => H n x i-euclideanPullbackGradient ψ hw.weakGrad x i) 2 μ)
      atTop (𝓝 0) := by
    fin_cases i
    · change Tendsto
        (fun n => eLpNorm (fun x => H n x 0-euclideanPullbackGradient ψ hw.weakGrad x 0) 2 μ)
        atTop (𝓝 0)
      simp_rw [hdiff0]
      apply eLpNorm_add_tendsto_zero
        (fun n => (hdGmem n 0).aestronglyMeasurable)
        (fun n => (bounded_multiplier_memLp hc hcbound (hdGmem n 1)).aestronglyMeasurable)
        (hdGlim 0)
      exact bounded_multiplier_eLpNorm_tendsto hcbound (hdGlim 1)
    · change Tendsto
        (fun n => eLpNorm (fun x => H n x 1-euclideanPullbackGradient ψ hw.weakGrad x 1) 2 μ)
        atTop (𝓝 0)
      simpa only [hdiff1] using hdGlim 1
  let hv : DeGiorgi.MemW1pWitness 2 (u ∘ F) S := {
    memLp := hpull
    weakGrad := euclideanPullbackGradient ψ hw.weakGrad
    weakGrad_component_memLp := htarget
    isWeakGrad := by
      intro i
      apply DeGiorgi.HasWeakPartialDeriv.of_eLpNormApprox_p hS (p := 2) (by norm_num)
        (ψ := fun n => φ n ∘ F) (gψ := fun n x => H n x i)
      · simpa using hpull
      · simpa using htarget i
      · exact fun n => hweak n i
      · simpa using hfunmem
      · simpa using hfunlim
      · simpa using fun n => hgradmem n i
      · simpa using hgradlim i }
  have happrox01 (n : ℕ) : DeGiorgi.MemH01 (φ n ∘ F) S :=
    graph_compact_test_memH01 hΩ hψ ((hφsmooth n).of_le (by norm_cast)) (hφcpt n) (hφsub n)
  let hwApprox (n : ℕ) : DeGiorgi.MemW1pWitness 2 (φ n ∘ F) S :=
    compactC1Witness hS (hφpull n) (euclideanGraphLift_compact_comp hψ (hφcpt n))
  have heH (n : ℕ) (i : Fin 2) :
      (fun x => (hwApprox n).weakGrad x i) = (fun x => H n x i) := hclass n i
  have hgFinal (i : Fin 2) : Tendsto
      (fun n => eLpNorm (fun x => (hwApprox n).weakGrad x i-hv.weakGrad x i) 2 μ)
      atTop (𝓝 0) := by
    change Tendsto
      (fun n => eLpNorm (fun x => (hwApprox n).weakGrad x i-euclideanPullbackGradient ψ hw.weakGrad x i) 2 μ)
      atTop (𝓝 0)
    have he (n : ℕ) :
        (fun x => (hwApprox n).weakGrad x i-euclideanPullbackGradient ψ hw.weakGrad x i) =
        (fun x => H n x i-euclideanPullbackGradient ψ hw.weakGrad x i) := by
      funext x
      rw [congrFun (heH n i) x]
    simp_rw [he]
    exact hgradlim i
  exact memH01_of_l2_witness_limit hS hv happrox01 hwApprox hfunlim hgFinal

end RadialPower.ProjectionBoundaryGeometry
