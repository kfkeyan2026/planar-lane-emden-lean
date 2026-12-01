import RobinMinimumGreenDifferenceLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient LeastEnergy LeastEnergy.Actual RadialPower.MatchingGreen
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private theorem closure_continuous_memLp_top (D : Domain) {f : Plane→ℝ}
    (hf : ContinuousOn f (closure D.region)) : MemLp f ∞ (volume.restrict D.region) := by
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨B,hB⟩ := D.compact.exists_bound_of_continuousOn hf
  apply MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet) B
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact hB x (subset_closure hx)

/-- The actual least-energy source pair cannot increase its literal Green
interaction under any genuine compactly supported area transport. All
operator bounds, source norms, representative identities and cutoff
limits are supplied internally from the same original solution. -/
theorem actual_least_energy_green_difference_nonpos (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
    (Z : Solution D p q) (hZ : IsLeastEnergy Z)
    {a b : Plane} (Φ : AreaTransport D.region a b) :
    (∫x in D.region,∫y in D.region,
      (canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (Φ.map x,Φ.map y)-
       canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,y))*
        (Z.v y)^p*(Z.u x)^q) ≤ 0 := by
  let hb := D.compact.isBounded.subset subset_closure
  let μ := volume.restrict D.region
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let r := ENNReal.ofReal ((p+1)/p)
  let s := ENNReal.ofReal (q+1)
  let t := ENNReal.ofReal ((q+1)/q)
  let : Fact (1 ≤ r) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ s) := ⟨quotient_target_exponent hq⟩
  let : Fact (1 ≤ t) := ⟨quotient_source_exponent hq⟩
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hsps : ((q+1)/q).HolderConjugate (q+1) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(lt_div_iff₀ hq0).mpr (by linarith),?_⟩
    field_simp
  let : ENNReal.HolderConjugate s t := hsps.symm.ennrealOfReal
  have hfc : ContinuousOn (fun x=>(Z.v x)^p) (closure D.region) :=
    Z.continuous_v.rpow_const (fun _ _=>Or.inr hp0.le)
  have hgc : ContinuousOn (fun x=>(Z.u x)^q) (closure D.region) :=
    Z.continuous_u.rpow_const (fun _ _=>Or.inr hq0.le)
  have hfM := closure_continuous_memLp_top D hfc
  have hgM := closure_continuous_memLp_top D hgc
  have hfz : ∀x∈frontier D.region,(Z.v x)^p=0 := by
    intro x hx
    rw [Z.boundary_v x hx,Real.zero_rpow hp0.ne']
  have hgz : ∀x∈frontier D.region,(Z.u x)^q=0 := by
    intro x hx
    rw [Z.boundary_u x hx,Real.zero_rpow hq0.ne']
  let R := diam (closure D.region)+1
  have hR : 0<R := by dsimp [R];positivity
  have hdiam : ∀x∈closure D.region,∀y∈D.region,‖x-y‖<R := by
    intro x hx y hy
    rw [←dist_eq_norm]
    exact (dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)).trans_lt
      (by dsimp [R];linarith)
  have hr : 1<(p+1)/p := (lt_div_iff₀ hp0).mpr (by linarith)
  have hbound := boundedGreenToLp_has_norm_bound D.isOpen hb hg hR hr
    (original_young_exponents hp hq).2.2.2.1 hdiam
  have he := green_transport_difference_eq D hg r s t ENNReal.ofReal_ne_top hbound Φ
    (fun x=>(Z.v x)^p) (fun x=>(Z.u x)^q) hfM hgM hfc hgc hfz hgz
  obtain ⟨f,g,hf,hgg,hfΦ,hgΦ,_hfn,_hgn,_hfN,_hgN,_hpair,hnon⟩ :=
    actual_transport_sources_pairing D hg hconn hp hq Z hZ Φ
  let F := hfM.toLp (fun x=>(Z.v x)^p)
  let G := hgM.toLp (fun x=>(Z.u x)^q)
  let FΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain F
  let GΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain G
  have hfEq : linftyInclusion μ r F=f :=
    Lp.ext (((linftyInclusion_coeFn μ r F).trans (MemLp.coeFn_toLp hfM)).trans (Filter.EventuallyEq.symm hf))
  have hgEq : linftyInclusion μ t G=g :=
    Lp.ext (((linftyInclusion_coeFn μ t G).trans (MemLp.coeFn_toLp hgM)).trans (Filter.EventuallyEq.symm hgg))
  have hfΦEq : linftyInclusion μ r FΦ=
      Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain f := by
    apply Lp.ext
    exact ((linftyInclusion_coeFn μ r FΦ).trans
      ((Lp.coeFn_compMeasurePreserving F Φ.inverse_preserves_domain).trans
        (Φ.inverse_preserves_domain.quasiMeasurePreserving.ae_eq (MemLp.coeFn_toLp hfM)))).trans (Filter.EventuallyEq.symm hfΦ)
  have hgΦEq : linftyInclusion μ t GΦ=
      Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain g := by
    apply Lp.ext
    exact ((linftyInclusion_coeFn μ t GΦ).trans
      ((Lp.coeFn_compMeasurePreserving G Φ.inverse_preserves_domain).trans
        (Φ.inverse_preserves_domain.quasiMeasurePreserving.ae_eq (MemLp.coeFn_toLp hgM)))).trans (Filter.EventuallyEq.symm hgΦ)
  change (∫x in D.region,greenLpOperator D.isOpen hb hg r s (linftyInclusion μ r FΦ) x*
      linftyInclusion μ t GΦ x)-
    (∫x in D.region,greenLpOperator D.isOpen hb hg r s (linftyInclusion μ r F) x*
      linftyInclusion μ t G x)=_ at he
  rw [hfΦEq,hgΦEq,hfEq,hgEq] at he
  exact he.symm ▸ hnon

end PlanarPDE.RobinMinimum
