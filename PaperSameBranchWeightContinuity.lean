import PaperSameBranchCoefficientContinuity
import LinearActualWeightContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear
open Matching MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual common translation weights share the same joint parameter
continuity, with the original product index set and the literal scales. -/
theorem actual_same_branch_weights_continuous {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) {K : Set (Fin n→Plane)}
    (hK : IsCompact K) (hsub : K⊆admissibleConfigurations n Ω)
    {χ : ℝ→ℝ} (hχ : Continuous χ) :
    ∃ P : ℝ, 0<P ∧ ∀p : ℝ,P≤p →
      ∀ z:Icc k₀ k₁ × K → Fin n→ℝ×ℝ,
      (∀t,matchingSystem p t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2 (z t)=0) →
      (∀t,‖z t-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
      ∃ Q:(Icc k₀ k₁ × K)→(Fin n×Fin 2)→closure Ω →ᵇ ℝ,
        (∀ j, Continuous (fun t => Q t j)) ∧ ∀ t j, ∀ x : closure Ω,
        Q t j x=translationTestingWeight χ
          (Real.exp (-(p*concentrationRate t.1+(z t j.1).1))) ((t.2 : Fin n → Plane) j.1) j.2 x := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P,hP,hzcont⟩ := canonical_matching_family_joint_continuous hΩ hb hgraph hJ hk₀ hk hK hsub
  refine ⟨P,hP,?_⟩
  intro p hp z hz htube
  have hzc := hzcont p hp z hz htube
  let T:=Icc k₀ k₁ × K
  have hkC : Continuous (fun t:T=>(t.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have hrate : Continuous (fun t:T=>concentrationRate t.1) :=
    hkC.div (continuous_const.mul (continuous_const.add hkC)) (fun t=>by
      have hkt : 0<(t.1:ℝ) := hk₀.trans_le t.1.property.1
      positivity)
  let δ:=fun (t:T) (i:Fin n)=>Real.exp (-(p*concentrationRate t.1+(z t i).1))
  have hd (i:Fin n) : Continuous (fun t:T=>δ t i) := Real.continuous_exp.comp
    (((continuous_const.mul hrate).add (((continuous_apply i).comp hzc).fst)).neg)
  have hx (i:Fin n) : Continuous (fun t:T=>(t.2:Fin n→Plane) i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  let Q:T→(Fin n×Fin 2)→closure Ω →ᵇ ℝ:=fun t j=>BoundedContinuousFunction.mkOfCompact
    (⟨fun x:closure Ω=>translationTestingWeight χ (δ t j.1) ((t.2 : Fin n → Plane) j.1) j.2 x,
      (translationTestingWeight_continuous hχ (δ t j.1) ((t.2 : Fin n → Plane) j.1) j.2).comp continuous_subtype_val⟩:
      C(closure Ω,ℝ))
  refine ⟨Q,?_,fun _ _ _=>rfl⟩
  intro j
  exact translationTestingWeight_closed_continuous hχ (hd j.1) (fun _=>Real.exp_pos _) (hx j.1) j.2

end PlanarArxiv.Construction
