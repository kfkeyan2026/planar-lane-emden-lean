import NonlinearCutoffEnergyRootRepair
import NonlinearExteriorLaplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_solution_isH01Poisson_laplacian {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N→E)}
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ→ℝ} (hχ : Continuous χ) {f g u v : E→ℝ} {c : Fin N×Fin 2→ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hs : d.Solution χ f g u v c) (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω) :
    IsH01Poisson Ω (fun x=>-Laplacian.laplacian u x) u ∧
      IsH01Poisson Ω (fun x=>-Laplacian.laplacian v x) v := by
  have hA : ContinuousOn d.potentialU (closure Ω) :=
    (d.sumV_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hp]))).const_mul d.p
  have hB : ContinuousOn d.potentialV (closure Ω) :=
    (d.sumU_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hq]))).const_mul (d.κ*d.p)
  have hQ : Continuous (fun x:E=>∑j,c j*d.testingWeight χ j x) :=
    continuous_finsetSum _ (fun j _=>(translationTestingWeight_continuous hχ _ _ _).const_mul (c j))
  have hU:=poisson_pointwise_of_C2_representative hΩ
    (((hA.mul hs.hv).add (hf.add hQ.continuousOn)).mono subset_closure) hs.hPu hu EventuallyEq.rfl
  have hV:=poisson_pointwise_of_C2_representative hΩ
    (((hB.mul hs.hu).add (hg.add hQ.continuousOn)).mono subset_closure) hs.hPv hv EventuallyEq.rfl
  exact ⟨isH01Poisson_source_congr hΩ hs.hPu (fun x hx=>(hU x hx).1.symm),
    isH01Poisson_source_congr hΩ hs.hPv (fun x hx=>(hV x hx).1.symm)⟩

/-- The very same nonlinear correction has small genuine local W12 energy
on any fixed smooth patch away from all centers. The patch may cross the
physical boundary; no gradient estimate or target Sobolev bound is assumed. -/
theorem actual_nonlinear_exterior_cutoff_w12 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r)
    {ζ : E→ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ : HasCompactSupport ζ) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      (∀x∈Ω∩tsupport ζ,∀i,r ≤ ‖x-d.ξ i‖)→
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c : Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c→
      ‖z‖ ≤ M*a→(∑j,|c j|) ≤ Cc*a/d.p→
      DeGiorgi.MemH01 (fun x=>ζ x*closedDatumExtension z.1 x) Ω ∧
      DeGiorgi.MemH01 (fun x=>ζ x*closedDatumExtension z.2 x) Ω ∧
      ∀wU : DeGiorgi.MemW1pWitness 2 (fun x=>ζ x*closedDatumExtension z.1 x) Ω,
      ∀wV : DeGiorgi.MemW1pWitness 2 (fun x=>ζ x*closedDatumExtension z.2 x) Ω,
        w12Size wU+w12Size wV ≤ C*a := by
  obtain ⟨P,D,hP,hD,hExt⟩ := actual_nonlinear_exterior_laplacian_small
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hM hCc hr
  obtain ⟨A,hA,hEnergy⟩ := cutoff_poisson_w12_of_local_sup_uniform hΩ hb hζ hcζ
  refine ⟨P,2*A*(M+D),hP,by positivity,?_⟩
  intro d hp hfar z c a F hs hz hc
  obtain ⟨hu,hv,hLap⟩ := hExt d hp z c hs hz hc
  obtain ⟨hPu,hPv⟩ := actual_solution_isH01Poisson_laplacian d hχ.continuous
    (closedDatumExtension F.1).continuous.continuousOn
    (closedDatumExtension F.2).continuous.continuousOn hs hu hv
  have ha : 0 ≤ a := Real.rpow_nonneg (Real.exp_pos _).le _
  have hsmall : 0 ≤ (M+D)*a := by positivity
  have hvalU (x : E) (_hx : x∈Ω) : |closedDatumExtension z.1 x| ≤ (M+D)*a := by
    have hh : |closedDatumExtension z.1 x| ≤ M*a :=
      ((closedDatumExtension z.1).norm_coe_le_norm x).trans
        (by rw [closedDatumExtension_norm]; exact (norm_fst_le z).trans hz)
    nlinarith
  have hvalV (x : E) (_hx : x∈Ω) : |closedDatumExtension z.2 x| ≤ (M+D)*a := by
    have hh : |closedDatumExtension z.2 x| ≤ M*a :=
      ((closedDatumExtension z.2).norm_coe_le_norm x).trans
        (by rw [closedDatumExtension_norm]; exact (norm_snd_le z).trans hz)
    nlinarith
  have hfU (x : E) (hx : x∈Ω∩tsupport ζ) :
      |-Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) x| ≤ (M+D)*a := by
    have hh:=hLap x hx.1 (hfar x hx)
    rw [abs_neg]
    nlinarith [abs_nonneg (closedDatumExtension z.1 x),abs_nonneg (closedDatumExtension z.2 x),
      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) x)]
  have hfV (x : E) (hx : x∈Ω∩tsupport ζ) :
      |-Laplacian.laplacian (closedDatumExtension z.2 : E→ℝ) x| ≤ (M+D)*a := by
    have hh:=hLap x hx.1 (hfar x hx)
    rw [abs_neg]
    nlinarith [abs_nonneg (closedDatumExtension z.1 x),abs_nonneg (closedDatumExtension z.2 x),
      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.1 : E→ℝ) x)]
  obtain ⟨hU,hUb⟩ := hEnergy _ _ hPu _ hsmall hvalU hfU
  obtain ⟨hV,hVb⟩ := hEnergy _ _ hPv _ hsmall hvalV hfV
  refine ⟨hU,hV,?_⟩
  intro wU wV
  nlinarith [hUb wU,hVb wV]

end RadialPower.NonlinearFixedPoint
