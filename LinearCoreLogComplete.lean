import LinearActualCoreLogTail
import LinearCoreLogForcing
import LinearCoreLogMultiplier
import LinearActualCoreMeasurableMoments
import LinearCoreGeneralMoment
import LinearActualBranchGeometricSources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The three literal estimates in the manuscript, including genuine
absolute integrability and the printed nonnegative exterior error. -/
structure CoreLogarithmicEstimates {N:ℕ} (Ω:Set E) (ρ m σ p ε C:ℝ)
    (χ:ℝ→ℝ) (δ:Fin N→ℝ) (ξ:Fin N→E) (q:E→ℝ) : Prop where
  potential_integrable : ∀i,IntegrableOn (fun x=>(1+|Real.log (‖x-ξ i‖/δ i)|)*q x) (ball (ξ i) (3*ρ))
  potential_tail : ∀i R,2≤R→
    (∫x in ball (ξ i) (3*ρ) \ ball (ξ i) (R*δ i),(1+|Real.log (‖x-ξ i‖/δ i)|)*q x)≤
      C*R^(2-m)*(1+Real.log R)+C*p*ε^(m-2)
  forcing : ∀i f,ContinuousOn f (closure Ω)→
    IntegrableOn (fun x=>|Real.log (‖x-ξ i‖/δ i)| *|f x|) (ball (ξ i) (3*ρ)) ∧
    (∫x in ball (ξ i) (3*ρ),|Real.log (‖x-ξ i‖/δ i)| *|f x|)≤
      C*p*starGauge Ω (residualWeight σ δ ξ) f
  multiplier : ∀i j,IntegrableOn (fun x=>|Real.log (‖x-ξ i‖/δ i)| *
      |translationTestingWeight χ (δ i) (ξ i) j x|) (ball (ξ i) (3*ρ)) ∧
    (∫x in ball (ξ i) (3*ρ),|Real.log (‖x-ξ i‖/δ i)| *
      |translationTestingWeight χ (δ i) (ξ i) j x|)≤C

/-- Genuine construction of the same matching branch and projections,
with one common threshold and constant for all three core estimates.
No projection, geometric-error or potential-bound premise is added. -/
theorem core_logarithmic_integrability {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ σ B:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) (hρ:0<ρ) (hσ:0<σ) (hσ2:σ<2)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ:ℝ→ℝ} (hχ:Continuous χ) (hχb:∀r,|χ r|≤B) :
    ∃(U:Set (Fin N→E)) (P C H Cg:ℝ),IsOpen U ∧ K⊆U ∧ 0<P ∧ 0<C ∧ 0≤H ∧ 0<Cg ∧
      ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→2<p ∧ 2<κ*p ∧
      ∀hp:1<p,∀hq:1<κ*p,
      ∃z:(Fin N→E)→Fin N→ℝ×ℝ,ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ‖<1) ∧
        ∀ξ∈K,∃RU RV:Fin N→E→ℝ,
          ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) RU RV ∧
          (∀i,|(z ξ i).1|≤H ∧ |(z ξ i).2|≤H) ∧
          (∀i x,x∈ball (ξ i) (3*ρ)→|actualErrorU hΩ hb hgraph p κ ξ (z ξ) i x|+
            |actualErrorV hΩ hb hgraph p κ ξ (z ξ) i x|≤Cg*‖x-ξ i‖) ∧
          (∀i x,x∈ball (ξ i) (3*ρ)→|localRemainderU hΩ hb hgraph p κ hp hq ξ (z ξ) RU i x|+
            |localRemainderV hΩ hb hgraph p κ hp hq ξ (z ξ) RV i x|≤
              Cg*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
          CoreLogarithmicEstimates Ω ρ m σ p (Real.exp (-(p*concentrationRate κ))) C χ
            (fun i=>Real.exp (-(p*concentrationRate κ+(z ξ i).1))) ξ
            (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ (z ξ) RV x+
              projectedPotentialV hΩ hb hgraph p κ hp hq ξ (z ξ) RU x) := by
  obtain ⟨U,P₀,_Cs,Cg,H,hU,hKU,hP₀,_hCs,hCg,hH,hmain⟩:=actual_branch_geometric_rescaled_sources
    hΩ hb hgraph hJ hk₀ hk hm hK hsub hρ (by linarith : 0≤2+σ) hσ2.le hinside hsep hχb
  obtain ⟨Pt,Ct,hPt,hCt,htail⟩:=uniform_actual_core_log_tail (N:=N) hΩ hb hgraph hJ hk₀ hk hm
    hρ hH hCg.le hCg.le
  obtain ⟨Cf,hCf,hforce⟩:=actual_core_forcing_log_bound (N:=N) hb hρ hH hσ
  obtain ⟨Cq,hCq,hweight⟩:=translationTestingWeight_log_integrable_bound hχ hχb
  let C:=Ct+Cf+Cq
  have hC:0<C := by dsimp [C]; positivity
  have htC:Ct≤C := by dsimp [C]; linarith
  have hfC:Cf≤C := by dsimp [C]; linarith
  have hqC:Cq≤C := by dsimp [C]; linarith
  refine ⟨U,max P₀ Pt,C,H,Cg,hU,hKU,hP₀.trans_le (le_max_left _ _),hC,hH,hCg,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hdata⟩:=hmain p κ ((le_max_left _ _).trans hpP) hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hzC,hz,hproj⟩:=hdata hp hq
  refine ⟨z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hzb,herr,hrem,_hRHS⟩:=hproj ξ hξ
  have hins (i:Fin N):ball (ξ i) (3*ρ)⊆Ω :=
    (ball_subset_ball (by linarith)).trans (hinside ξ hξ i)
  have ht (i:Fin N):=htail p κ ((le_max_right _ _).trans hpP) hκ hp hq ξ (z ξ) hzb RU RV hspec
    (hz ξ (hKU hξ)).1 i (hins i) (herr i) (hrem i)
  refine ⟨RU,RV,hspec,hzb,herr,hrem,⟨fun i=>(ht i).1,?_,?_,?_⟩⟩
  · intro i R hR
    apply ((ht i).2 R hR).trans
    have hpow:0≤R^(2-m) := Real.rpow_nonneg (by linarith) _
    have hl:0≤1+Real.log R := by linarith [Real.log_nonneg (show 1≤R by linarith)]
    have hle:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htC hpow) hl
    have hex:0≤C*p*(Real.exp (-(p*concentrationRate κ)))^(m-2) := by
      exact mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.rpow_nonneg (Real.exp_pos _).le _)
    linarith
  · intro i f hf
    obtain ⟨hI,hbound⟩:=hforce p κ (by linarith) (hk₀.trans_le hκ.1)
      (fun j=>(z ξ j).1) (fun j=>(hzb j).1) ξ (hsep ξ hξ) i (hins i) f hf
    refine ⟨hI,hbound.trans ?_⟩
    have hT:= (continuous_datum_starGauge hb hf (fun x _=>
      (residualWeight_bounds σ (fun j=>Real.exp (-(p*concentrationRate κ+(z ξ j).1))) ξ
        (fun _=>Real.exp_pos _) x).1)).2.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfC (by linarith)) hT
  · intro i j
    have hh:=hweight (Real.exp (-(p*concentrationRate κ+(z ξ i).1))) (Real.exp_pos _) (ξ i) j
    exact ⟨hh.1.integrableOn,(hh.2.2 (3*ρ)).trans hqC⟩

/-- The concluding logarithmic-moment assertion for uniformly bounded
measurable test functions and the given local inner coefficient limits.
Only compact control of kappa is used; convergence of kappa is not required. -/
theorem core_logarithmic_integrability_moments {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (p κ:ℕ→ℝ) (hp:Tendsto p atTop atTop)
    (hκI:∀n,κ n∈Icc k₀ k₁)
    (hp1:∀n,1<p n) (hq1:∀n,1<κ n*p n)
    (ξ:ℕ→Fin N→E) (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ)
    (hz:∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H)
    (hspec:∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
      (ξ n) (z n) (RU n) (RV n))
    (hmatch:∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0)
    (i:Fin N) (hinside:∀n,ball (ξ n i) ρ⊆Ω)
    (herr:∀n x,x∈ball (ξ n i) ρ→
      |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
      |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖)
    (hrem:∀n x,x∈ball (ξ n i) ρ→
      |localRemainderU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n) i x|+
      |localRemainderV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n) i x|≤
        Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n)

    (QA QB:E→ℝ)
    (hQA:∀R:ℝ,TendstoUniformlyOn (fun n=>rescaledProjectedPotentialU hΩ hb hgraph
      (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n) i) QA atTop (closedBall 0 R))
    (hQB:∀R:ℝ,TendstoUniformlyOn (fun n=>rescaledProjectedPotentialV hΩ hb hgraph
      (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n) i) QB atTop (closedBall 0 R))
    (w:ℕ→E→ℝ) (W:E→ℝ) {M:ℝ} (hM:0≤M)
    (hwm:∀n,AEStronglyMeasurable (w n) (volume.restrict (ball (ξ n i) ρ)))
    (hwb:∀n x,x∈ball (ξ n i) ρ→|w n x|≤M)
    (hw:∀R:ℝ,TendstoUniformlyOn
      (fun n y=>w n (ξ n i+Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))•y))
      W atTop (closedBall 0 R)) :
    let δ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
    let AU:=fun n=>projectedPotentialU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n)
    let AV:=fun n=>projectedPotentialV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n)
    (∀ᶠn in atTop,IntegrableOn (fun x=>Real.log (‖x-ξ n i‖/δ n)*AU n x*w n x) (ball (ξ n i) ρ) ∧
      IntegrableOn (fun x=>Real.log (‖x-ξ n i‖/δ n)*AV n x*w n x) (ball (ξ n i) ρ)) ∧
    Integrable (fun y=>Real.log ‖y‖*QA y*W y) ∧
    Integrable (fun y=>Real.log ‖y‖*QB y*W y) ∧
    Tendsto (fun n=>∫x in ball (ξ n i) ρ,Real.log (‖x-ξ n i‖/δ n)*AU n x*w n x) atTop
      (𝓝 (∫y:E,Real.log ‖y‖*QA y*W y)) ∧
    Tendsto (fun n=>∫x in ball (ξ n i) ρ,Real.log (‖x-ξ n i‖/δ n)*AV n x*w n x) atTop
      (𝓝 (∫y:E,Real.log ‖y‖*QB y*W y)) := by
  exact actual_projected_log_moments_of_inner_limits hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr
    p κ hp hκI hp1 hq1 ξ z RU RV hz hspec hmatch i hinside herr hrem
    QA QB hQA hQB w W hM hwm hwb hw

end RadialPower.LinearInverse
