import ReducedActualCorrectionJointC1
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedActualCorrectionGradientFamily
import PaperReducedActualCorrectionExteriorSupply
import ReducedExteriorGradientJointC1
import ReducedBCFValueJoint
import ReducedGradientRieszDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge TransportCorrection ReducedEquations
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Joint C1 of the actual correction's complete value/gradient field. All
closed gradient regularity and uniform spatial Holder estimates are supplied
from the same actual nonlinear correction. The threshold precedes the family.
Interior K is explicit; a neighbourhood donor is used for original boundary points. -/
theorem actual_correction_joint_field_C1 {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η C₀ r₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2+σ < m)
    (hρ : 0<ρ) (hH : 0≤H) (hCg : 0≤Cg) (hCr : 0≤Cr)
    {K : Set (Fin N → Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations N Ω)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0<σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀ s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1) (hC₀ : 0<C₀) (hr₀ : 0<r₀) :
    ∃ P : ℝ,0<P ∧ ∀ p≥P,
    ∀ d : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
    (∀ t,(d t).p=p) → (∀ t,(d t).κ=t.1) → (∀ t,(d t).ξ=t.2) →
    (∀ t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
    ∀ w : ∀ t,ActualNonlinearCorrection (d t) χ η C₀,
    ∀ κ : Icc k₀ k₁,
    ∀ Z : (Fin N → Plane) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ),
    (∀ ξ:K,Z ξ=((w (κ,ξ)).closedPair,(w (κ,ξ)).c)) →
    ContDiffOn ℝ 1 Z (interior K) →
    ∀ q:(Fin N → Plane)×Plane, q.1∈interior K → q.2∈Ω → (∀ i,r₀<‖q.2-q.1 i‖) →
      ContDiffAt ℝ 1 (fun z:(Fin N → Plane)×Plane =>
        ((closedDatumExtension (Z z.1).1.1 z.2,closedDatumExtension (Z z.1).1.2 z.2),
         (DeGiorgi.smoothGradField (closedDatumExtension (Z z.1).1.1) z.2,
          DeGiorgi.smoothGradField (closedDatumExtension (Z z.1).1.2) z.2))) q := by
  classical
  obtain ⟨Pg,hPg,hgrad⟩ := actual_correction_gradients_contDiffOn hΩ hb hgraph
    hJ hk₀ hk hH hK hsub (hχ.of_le (by norm_num)) hnear
  obtain ⟨Pj,A,hPj,hA,hjet⟩ := actual_correction_exterior_spatial_jets hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hC₀ hr₀ (α:=((α₀:ℝ)/2)) (half_pos hα₀)
      (by linarith [hα₀1]) (half_le_self hα₀.le)
  refine ⟨max Pg Pj,hPg.trans_le (le_max_left _ _),?_⟩
  intro p hp d hdp hdk hdx htube w κ Z hZ hZc
  have hpg : Pg≤p := (le_max_left _ _).trans hp
  have hpj : Pj≤p := (le_max_right _ _).trans hp
  obtain ⟨GU,GV,hGU,hGV,heG⟩ := hgrad p hpg d hdp hdk hdx htube w κ Z hZ hZc
  let fU : (Fin N → Plane) → Plane → ℝ := fun t => closedDatumExtension (Z t).1.1
  let fV : (Fin N → Plane) → Plane → ℝ := fun t => closedDatumExtension (Z t).1.2
  have he (t : K) : EqOn (fU t) (w (κ,t)).φ (closure Ω) ∧
      EqOn (fV t) (w (κ,t)).ψ (closure Ω) := by
    simpa only [fU,fV,hZ] using (w (κ,t)).closedPair_eq
  have hGUe t (ht:t∈interior K) x (hx:x∈Ω) :
      GU t ⟨x,subset_closure hx⟩=fderiv ℝ (fU t) x := by
    let tK : K := ⟨t,interior_subset ht⟩
    calc
      _ = fderivWithin ℝ (w (κ,tK)).φ (closure Ω) x := (heG tK ht ⟨x,subset_closure hx⟩).1
      _ = fderivWithin ℝ (fU t) (closure Ω) x :=
        (fderivWithin_congr' (he tK).1 (subset_closure hx)).symm
      _ = _ := fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
  have hGVe t (ht:t∈interior K) x (hx:x∈Ω) :
      GV t ⟨x,subset_closure hx⟩=fderiv ℝ (fV t) x := by
    let tK : K := ⟨t,interior_subset ht⟩
    calc
      _ = fderivWithin ℝ (w (κ,tK)).ψ (closure Ω) x := (heG tK ht ⟨x,subset_closure hx⟩).2
      _ = fderivWithin ℝ (fV t) (closure Ω) x :=
        (fderivWithin_congr' (he tK).2 (subset_closure hx)).symm
      _ = _ := fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
  have hspace t (ht:t∈interior K) x (hx:x∈Ω) :
      DifferentiableAt ℝ (fU t) x ∧ DifferentiableAt ℝ (fV t) x := by
    let tK : K := ⟨t,interior_subset ht⟩
    have heu : fU t =ᶠ[𝓝 x] (w (κ,tK)).φ := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact (he tK).1 (subset_closure hy)
    have hev : fV t =ᶠ[𝓝 x] (w (κ,tK)).ψ := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact (he tK).2 (subset_closure hy)
    exact ⟨(((w (κ,tK)).hφ.mono subset_closure).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
      (by norm_num) |>.congr_of_eventuallyEq heu,
      (((w (κ,tK)).hψ.mono subset_closure).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
      (by norm_num) |>.congr_of_eventuallyEq hev⟩
  have hfu : ContDiffOn ℝ 1 (fun z:(Fin N → Plane)×Plane => fU z.1 z.2) (interior K×ˢΩ) := by
    apply bcf_value_joint_contDiffOn_one isOpen_interior hΩ subset_closure
      (fun t => (Z t).1.1) hZc.fst.fst GU hGU.continuousOn fU
    · intro t _ x hx
      exact (closedDatumExtension_apply _ x (subset_closure hx)).symm
    · intro t ht x hx
      rw [hGUe t ht x hx]
      exact (hspace t ht x hx).1.hasFDerivAt
  have hfv : ContDiffOn ℝ 1 (fun z:(Fin N → Plane)×Plane => fV z.1 z.2) (interior K×ˢΩ) := by
    apply bcf_value_joint_contDiffOn_one isOpen_interior hΩ subset_closure
      (fun t => (Z t).1.2) hZc.fst.snd GV hGV.continuousOn fV
    · intro t _ x hx
      exact (closedDatumExtension_apply _ x (subset_closure hx)).symm
    · intro t ht x hx
      rw [hGVe t ht x hx]
      exact (hspace t ht x hx).2.hasFDerivAt
  let ε : ℝ := (Real.exp (-(p*concentrationRate κ)))^η
  have hjs t (ht:t∈interior K) :
      ActualExteriorC2Bound Ω t r₀ ((α₀:ℝ)/2) (fU t) (fV t) (A*ε) := by
    let tK : K := ⟨t,interior_subset ht⟩
    have hh := hjet (d (κ,tK)) (by rw [hdp]; exact hpj) (w (κ,tK))
    have he' := PlanarArxiv.Construction.ActualExteriorC2Bound.congr_closed hh hΩ hb hgraph
      (he tK).1.symm (he tK).2.symm
    simpa only [hdp,hdk,hdx] using he'
  have hgc := exterior_gradients_joint_contDiffAt isOpen_interior hΩ
    (show 0≤A*ε by dsimp [ε]; positivity) (half_pos hα₀)
    (fun t:Fin N → Plane => t) continuousOn_id fU fV GU GV hGU hGV hGUe hGVe hjs
  intro q hq hx hfar
  obtain ⟨hdu,hdv⟩ := hgc q hq hx hfar
  have hvu := hfu.contDiffAt ((isOpen_interior.prod hΩ).mem_nhds ⟨hq,hx⟩)
  have hvv := hfv.contDiffAt ((isOpen_interior.prod hΩ).mem_nhds ⟨hq,hx⟩)
  have hgu := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.contDiffAt.comp q hdu
  have hgv := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.contDiffAt.comp q hdv
  convert (hvu.prodMk hvv).prodMk (hgu.prodMk hgv) using 1
  funext z
  simp only [smoothGradField_eq_gradient]
  rfl

end PlanarArxiv.Construction
