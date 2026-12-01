import EndpointClosedMeasureFunctional
import EndpointExhaustionCompactUniform

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem endpointMassCoefficient_continuousAt {κ:ℝ} (hκ:0<κ) (j:Fin 4) :
    ContinuousAt (fun k=>endpointMassCoefficient k j) κ := by
  have hd:1+κ≠0:=by positivity
  fin_cases j <;> dsimp [endpointMassCoefficient]
  · fun_prop
  · fun_prop
  · exact continuousAt_const
  · exact continuousAt_const

namespace EndpointCompactConstruction
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁:ℝ} {ξstar:Fin N→E}
  (F:EndpointCompactConstruction hΩ hb hg k₀ k₁ ξstar)

/-- Uniformly convergent closed tests may vary along the actual ratio path.
Both the density functional and its moving atomic target are treated here. -/
theorem path_measure_error_varying (hk₀:0<k₀) (hk:k₀≤k₁)
    {p:ℕ→ℝ} (hp:∀n,F.P≤p n) (hpl:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {κ₀:ℝ} (hκ:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 κ₀))
    (hκ₀:0<κ₀) {f:ℕ→closure Ω→ᵇℝ} {f₀:closure Ω→ᵇℝ}
    (hf:Tendsto f atTop (𝓝 f₀)) (j:Fin 4) :
    Tendsto (fun n=>|F.measureFunctional (p n) (hp n) (κ n) j (f n)-
      endpointMassCoefficient (κ n) j*(∑i,closedDatumExtension (f n) (ξstar i))|)
      atTop (𝓝 0) := by
  obtain ⟨M,_hM,hM⟩:=F.path_measureFunctional_lipschitz hk₀ hk hp hpl κ hκ hκ₀
  have hm:=EndpointExhaustion.varying_test_convergence
    (fun n=>F.measureFunctional (p n) (hp n) (κ n) j) hf
    (F.path_measureFunctional_fixed hk₀ hk hp hpl κ hκ hκ₀ f₀ j)
    (hM.mono (fun n hn=>hn j))
  have hs:Tendsto (fun n=>∑i,closedDatumExtension (f n) (ξstar i)) atTop
      (𝓝 (∑i,closedDatumExtension f₀ (ξstar i))):=by
    apply tendsto_finsetSum
    intro i hi
    have hx:ξstar i∈closure Ω:=subset_closure ((F.hKad (interior_subset F.hstar)).1 i)
    simp only [closedDatumExtension_apply _ _ hx]
    exact ((BoundedContinuousFunction.lipschitz_eval_const ⟨ξstar i,hx⟩).continuous.tendsto f₀).comp hf
  have ht:=((endpointMassCoefficient_continuousAt hκ₀ j).tendsto.comp hκ).mul hs
  simpa only [sub_self,abs_zero,Function.comp_apply] using (hm.sub ht).abs

/-- All four original normalized measure errors converge uniformly over the
whole compact ratio interval and the unit bounded-Lipschitz test class. -/
theorem measures_uniform (hk₀:0<k₀) (hk:k₀≤k₁) :
    ∀ε>0,∃Q:ℝ,F.P≤Q ∧ ∀p hp,Q≤p→∀κ:Icc k₀ k₁,
      ∀f:closure Ω→ᵇℝ,f∈EndpointExhaustion.boundedLipschitzTests (closure Ω)→
      ∀j:Fin 4,
        |endpointExponent p κ*(∫x in Ω,closedDatumExtension f x*F.measureDensity p hp κ j x)-
          endpointMassCoefficient κ j*(∑i,closedDatumExtension f (ξstar i))|<ε := by
  classical
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  let T:=(Icc k₀ k₁)×EndpointExhaustion.boundedLipschitzTests (closure Ω)
  let error:ℝ→T→ℝ:=fun p t=>if hp:F.P≤p then
    ∑j:Fin 4,|F.measureFunctional p hp t.1 j t.2.val-
      endpointMassCoefficient t.1 j*(∑i,closedDatumExtension t.2.val (ξstar i))| else 0
  have hseq:∀(p:ℕ→ℝ),(∀n,F.P≤p n)→Tendsto p atTop atTop→
      ∀(t:ℕ→T)(t₀:T),Tendsto t atTop (𝓝 t₀)→
        Tendsto (fun n=>error (p n) (t n)) atTop (𝓝 0):=by
    intro p hp hpl t t₀ ht
    have hkpath:Tendsto (fun n=>((t n).1:ℝ)) atTop (𝓝 (t₀.1:ℝ)):=
      (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp ht)
    have hfpath:Tendsto (fun n=>(t n).2.val) atTop (𝓝 t₀.2.val):=
      (continuous_subtype_val.tendsto _).comp ((continuous_snd.tendsto _).comp ht)
    have hall:=tendsto_finsetSum Finset.univ (fun j _=>
      F.path_measure_error_varying hk₀ hk hp hpl (fun n=>(t n).1) hkpath
        (hk₀.trans_le t₀.1.property.1) hfpath j)
    simpa only [error,dif_pos (hp _),Finset.sum_const_zero] using hall
  intro ε hε
  obtain ⟨Q,hPQ,hQ⟩:=EndpointExhaustion.uniform_threshold_of_compact_sequences F.P error hseq ε hε
  refine ⟨Q,hPQ,?_⟩
  intro p hp hpQ κ f hf j
  have hall:=hQ p hpQ (κ,⟨f,hf⟩)
  simp only [error,dif_pos hp] at hall
  exact (Finset.single_le_sum (fun k _=>abs_nonneg
    (F.measureFunctional p hp κ k f-endpointMassCoefficient κ k*
      (∑i,closedDatumExtension f (ξstar i)))) (Finset.mem_univ j)).trans_lt hall

end EndpointCompactConstruction
end RadialPower.ReducedEquations
