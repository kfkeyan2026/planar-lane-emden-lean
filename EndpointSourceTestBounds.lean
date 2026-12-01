import EndpointCompactSource
import EndpointExhaustionNormalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem nonnegative_density_test_bound {Ω:Set E} (hΩ:MeasurableSet Ω)
    {f:E→ℝ} (hi:IntegrableOn f Ω) (hn:∀x∈Ω,0≤f x) (φ:E→ᵇℝ) :
    |∫x in Ω,φ x*f x|≤(∫x in Ω,f x)*‖φ‖ := by
  have hh:=norm_integral_le_of_norm_le (hi.const_mul ‖φ‖) (show
      ∀ᵐx∂volume.restrict Ω,‖φ x*f x‖≤‖φ‖*f x by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [norm_mul,Real.norm_of_nonneg (hn x hx)]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x) (hn x hx))
  rw [integral_const_mul] at hh
  simpa only [Real.norm_eq_abs,mul_comm] using hh

/-- The four actual densities, in order: V^p, U^q, V^(p+1), U^(q+1). -/
def EndpointCompactConstruction.measureDensity {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁:ℝ} {ξstar:Fin N→E}
    (F:EndpointCompactConstruction hΩ hb hg k₀ k₁ ξstar)
    (p:ℝ) (hp:F.P≤p) (κ:Icc k₀ k₁) (j:Fin 4) (x:E) : ℝ :=
  let U:=(F.A p hp).correctedU (κ,F.Ξ p hp κ)
  let V:=(F.A p hp).correctedV (κ,F.Ξ p hp κ)
  ![V x^p,U x^((κ:ℝ)*p),V x^(p+1),U x^((κ:ℝ)*p+1)] j

theorem EndpointCompactConstruction.measureDensity_integrable_nonnegative
    {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁:ℝ} {ξstar:Fin N→E}
    (F:EndpointCompactConstruction hΩ hb hg k₀ k₁ ξstar)
    (p:ℝ) (hp:F.P≤p) (κ:Icc k₀ k₁) (j:Fin 4) :
    IntegrableOn (F.measureDensity p hp κ j) Ω ∧
      ∀x∈Ω,0≤F.measureDensity p hp κ j x := by
  let a:=F.A p hp
  let t:=(κ,F.Ξ p hp κ)
  have hp0:0<p:=F.hP.trans_le hp
  have hq0:0<(κ:ℝ)*p:=by
    have hh:=(a.d t).hq
    rw [a.hdp,a.hdk] at hh
    linarith
  have hcU:ContinuousOn (a.correctedU t) (closure Ω):=
    (a.d t).sumU_continuous.add (a.zC1 t).1.continuousOn
  have hcV:ContinuousOn (a.correctedV t) (closure Ω):=
    (a.d t).sumV_continuous.add (a.zC1 t).2.continuousOn
  have hs:= (F.selected p hp κ).2.2.2.2.2.2.1
  have hiU (e:ℝ) (he:0≤e):IntegrableOn (fun x=>a.correctedU t x^e) Ω:=
    ((hcU.rpow_const (fun _ _=>Or.inr he)).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hiV (e:ℝ) (he:0≤e):IntegrableOn (fun x=>a.correctedV t x^e) Ω:=
    ((hcV.rpow_const (fun _ _=>Or.inr he)).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hnU (e:ℝ) (x:E) (hx:x∈Ω):0≤a.correctedU t x^e:=
    Real.rpow_nonneg (hs x hx).1.le _
  have hnV (e:ℝ) (x:E) (hx:x∈Ω):0≤a.correctedV t x^e:=
    Real.rpow_nonneg (hs x hx).2.le _
  fin_cases j
  · exact ⟨hiV p hp0.le,hnV p⟩
  · exact ⟨hiU ((κ:ℝ)*p) hq0.le,hnU ((κ:ℝ)*p)⟩
  · exact ⟨hiV (p+1) (by linarith),hnV (p+1)⟩
  · exact ⟨hiU ((κ:ℝ)*p+1) (by linarith),hnU ((κ:ℝ)*p+1)⟩

/-- The actual normalized source and energy functionals have a common
operator bound along every compact-ratio path. It is derived from the four
true total-mass limits, uniformly over every bounded continuous test. -/
theorem EndpointCompactConstruction.path_four_test_bounds
    {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁:ℝ} {ξstar:Fin N→E}
    (F:EndpointCompactConstruction hΩ hb hg k₀ k₁ ξstar)
    (hk₀:0<k₀) (hk:k₀≤k₁)
    {p:ℕ→ℝ} (hp:∀n,F.P≤p n) (hpl:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {κ₀:ℝ} (hκ:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 κ₀))
    (hκ₀:0<κ₀) :
    ∃M:ℝ,0<M ∧ ∀ᶠn in atTop,∀j:Fin 4,∀φ:E→ᵇℝ,
      |endpointExponent (p n) (κ n)*(∫x in Ω,φ x*F.measureDensity (p n) (hp n) (κ n) j x)|
        ≤M*‖φ‖ := by
  let φ₁:=BoundedContinuousFunction.const E (1:ℝ)
  have hs:=(F.source hk₀ hk).source_measures p hp hpl κ κ₀ hκ hκ₀ φ₁
  have he:=F.energy.energy_measures p hp hpl κ κ₀ hκ hκ₀ φ₁
  let L:Fin 4→ℝ:=![2*Real.pi*Real.exp (1/(1+κ₀))*radialB κ₀*(N:ℝ),
    2*Real.pi*Real.exp (κ₀/(1+κ₀))*radialB κ₀*(N:ℝ),
    2*Real.pi*Real.exp 1*radialB κ₀*(N:ℝ),2*Real.pi*Real.exp 1*radialB κ₀*(N:ℝ)]
  have hlim (j:Fin 4):Tendsto (fun n=>p n*(∫x in Ω,F.measureDensity (p n) (hp n) (κ n) j x))
      atTop (𝓝 (L j)):=by
    fin_cases j
    · simpa [measureDensity,L,φ₁] using hs.1
    · simpa [measureDensity,L,φ₁] using hs.2
    · simpa [measureDensity,L,φ₁] using he.1
    · simpa [measureDensity,L,φ₁] using he.2
  let C:=∑j:Fin 4,(|L j|+1)
  have hC:0<C:=by
    apply Finset.sum_pos
    · intro j hj
      positivity
    · exact Finset.univ_nonempty
  have hall:∀ᶠn in atTop,∀j:Fin 4,
      p n*(∫x in Ω,F.measureDensity (p n) (hp n) (κ n) j x)≤C:=by
    apply eventually_all.mpr
    intro j
    have hj:= (hlim j).eventually (gt_mem_nhds (show L j < |L j|+1 by linarith [le_abs_self (L j)]))
    filter_upwards [hj] with n hn
    exact hn.le.trans (Finset.single_le_sum (f:=fun k:Fin 4=>|L k|+1)
      (fun k _=>by positivity) (Finset.mem_univ j))
  refine ⟨2*C+1,by positivity,?_⟩
  filter_upwards [hall] with n hn
  intro j φ
  have hp0:0<p n:=F.hP.trans_le (hp n)
  have hk0:0<(κ n:ℝ):=hk₀.trans_le (κ n).property.1
  have hρ:=endpointExponentRatio_bounds hk0
  have hd:=F.measureDensity_integrable_nonnegative (p n) (hp n) (κ n) j
  have hm:0≤∫x in Ω,F.measureDensity (p n) (hp n) (κ n) j x:=
    setIntegral_nonneg hΩ.measurableSet hd.2
  have hbnd:=nonnegative_density_test_bound hΩ.measurableSet hd.1 hd.2 φ
  have hmass:endpointExponent (p n) (κ n)*(∫x in Ω,F.measureDensity (p n) (hp n) (κ n) j x)≤2*C:=by
    unfold endpointExponent
    calc
      _=endpointExponentRatio (κ n)*(p n*(∫x in Ω,F.measureDensity (p n) (hp n) (κ n) j x)):=by ring
      _≤2*C:=mul_le_mul hρ.2 (hn j) (mul_nonneg hp0.le hm) (by norm_num)
  have hepos:0<endpointExponent (p n) (κ n):=mul_pos hρ.1 hp0
  rw [abs_mul,abs_of_pos hepos]
  calc
    _≤endpointExponent (p n) (κ n)*((∫x in Ω,F.measureDensity (p n) (hp n) (κ n) j x)*‖φ‖):=
      mul_le_mul_of_nonneg_left hbnd (mul_pos hρ.1 hp0).le
    _≤(2*C+1)*‖φ‖:=by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg φ)

end RadialPower.ReducedEquations
