import PaperMorseCutoffLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory DeGiorgi
open scoped Topology ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionBoundaryGeometry RadialPower.Geometric
local notation "E" => PlanarPDE.Plane

/-- Actual scalar solutions with N distinct positive energy atoms have at
least N strictly negative H01 directions. The only asymptotic inputs are
their original energy-measure convergence and outer value convergence. -/
theorem scalar_multicore_index_lower (D:Domain) (p:ℕ→ℝ)
    (hp:∀n,2≤p n) (hpt:Tendsto p atTop atTop) (Z:∀n,Solution D (p n) (p n))
    {N:ℕ} (a:Fin N→E) (ha:a∈RadialPower.Matching.admissibleConfigurations N D.region)
    {M:ℝ} (hM:0<M)
    (hmeasure:∀φ:E→ᵇℝ,Tendsto (fun n=>p n*(∫x in D.region,φ x*((Z n).u x)^(p n+1)))
      atTop (𝓝 (M*(∑i,φ (a i)))))
    (houter:∀T:Set E,IsCompact T→T⊆closure D.region\Set.range a→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|(Z n).u x|<ε):
    ∀ᶠn in atTop,N∈PaperRelativeIndex.negativeDimensions (physicalQ D (Z n) (hp n) (hp n)):=by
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
    rw[he,mul_one] at hh
    exact hh
  have hs(i:Fin N):∀ε>0,∀ᶠn in atTop,∀x∈tsupport (smoothGradField (η i)),|(Z n).u x|<ε:=by
    apply houter _ (compact_smoothGradField (hηc i))
    intro x hx
    refine ⟨subset_closure (hηs i (smoothGrad_tsupport_subset (η i) hx)),?_⟩
    rintro ⟨j,rfl⟩
    exact hgrad i j hx
  exact scalar_cutoffs_eventually_negative D p hp hpt Z (fun i=>(η i:E→ℝ))
    (fun i=>(hη i).of_le (by norm_num)) hηc hηs hηsep (fun _=>M) (fun _=>hM) hm hs

end PlanarArxiv.GroundStateEnergy
