import PaperMorseAmplitudeSeparation
import PaperMorseSelectedLower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory DeGiorgi
open scoped Topology ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionBoundaryGeometry RadialPower.Geometric
open PlanarPDE.NormalizedBoundary Construction RadialPower.Matching RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

/-- True positive energy atoms force at least N weighted spectral values
below every positive fixed threshold, by actual disjoint physical tests. -/
theorem scalar_multicore_spectral_separation (D:Domain) (p:ℕ→ℝ)
    (hp:∀n,2≤p n) (hpt:Tendsto p atTop atTop) (Z:∀n,Solution D (p n) (p n))
    {N:ℕ} (a:Fin N→E) (ha:a∈admissibleConfigurations N D.region)
    {M:ℝ} (hM:0<M)
    (hmeasure:∀φ:E→ᵇℝ,Tendsto (fun n=>p n*(∫x in D.region,φ x*((Z n).u x)^(p n+1)))
      atTop (𝓝 (M*(∑i,φ (a i)))))
    (houter:∀T:Set E,IsCompact T→T⊆closure D.region\Set.range a→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|(Z n).u x|<ε) (R:ℝ):
    ∀ᶠn in atTop,N∈PaperRelativeIndex.negativeDimensions (fun s:Energy D.isOpen=>
      inner ℝ (((R • (1:Energy D.isOpen→L[ℝ]Energy D.isOpen))-weightU D (Z n) (hp n)) s) s):=by
  classical
  obtain ⟨ρ,hρ,hinside,hsep⟩:=compact_configuration_radius D.isOpen
    (K:={a}) isCompact_singleton (singleton_subset_iff.mpr ha)
  obtain ⟨η,hη,hηc,hηs,hηsep,hval,hgrad⟩:=exists_disjoint_core_cutoffs a hρ
    (hinside a (mem_singleton a)) (hsep a (mem_singleton a))
  have hm(i:Fin N):Tendsto (fun n=>p n*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1)))
      atTop (𝓝 M):=by
    have hh:=hmeasure ((η i)^2)
    have he:(∑j,((η i)^2) (a j))=1:=by
      simp only[BoundedContinuousFunction.pow_apply,hval]
      simp
    rwa[he,mul_one] at hh
  have hs(i:Fin N):∀ε>0,∀ᶠn in atTop,∀x∈tsupport (smoothGradField (η i)),|(Z n).u x|<ε:=by
    apply houter _ (compact_smoothGradField (hηc i))
    intro x hx
    refine ⟨subset_closure (hηs i (smoothGrad_tsupport_subset (η i) hx)),?_⟩
    rintro ⟨j,rfl⟩
    exact hgrad i j hx
  exact scalar_cutoffs_eventually_below_threshold D p hp hpt Z (fun i=>(η i:E→ℝ))
    (fun i=>(hη i).of_le (by norm_num)) hηc hηs hηsep (fun _=>M) (fun _=>hM) hm hs R

/-- The original construction supplies the concentration and annular
decay hypotheses for every fixed spectral threshold, on the same A and Xi. -/
theorem actual_selected_scalar_spectral_separation (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (a:Fin N→E)
    (ha:a∈admissibleConfigurations N D.region)
    (hout:SelectedOuterLimit A Ξ a) (hE:SelectedEnergyLimit A Ξ a)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    (R:ℝ):
    ∀ᶠn in atTop,N∈PaperRelativeIndex.negativeDimensions (fun s:Energy D.isOpen=>
      inner ℝ (((R • (1:Energy D.isOpen→L[ℝ]Energy D.isOpen))-weightU D (Z n) (hp2 n)) s) s):=by
  have hmass:0<2*Real.pi*Real.exp 1*radialB 1:=by
    rw[(canonical_masses_closed_form zero_lt_one).2]
    positivity
  apply scalar_multicore_spectral_separation D p hp2 hpt Z a ha hmass
  · intro φ
    have hk:Tendsto (fun _ : ℕ=>(κ:ℝ)) atTop (𝓝 (1:ℝ)):=by
      simpa only[hκ] using (tendsto_const_nhds:Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1))
    have hh:=(hE.energy_measures p hp hpt (fun _=>κ) 1 hk zero_lt_one φ).2
    simp only[hκ,one_mul] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n=>by
      dsimp only
      congr 1
      apply setIntegral_congr_fun D.isOpen.measurableSet
      intro x hx
      dsimp only
      rw[hZ n (subset_closure hx)]
  · intro T hT hsub ε hε
    filter_upwards[selected_outer_unscaled_zero D hb hg A Ξ a ha hout p hp hp2 hpt κ T hT hsub ε hε]
      with n hn
    intro x hx
    rw[hZ n (hsub hx).1]
    exact hn x hx

end PlanarArxiv.GroundStateEnergy
