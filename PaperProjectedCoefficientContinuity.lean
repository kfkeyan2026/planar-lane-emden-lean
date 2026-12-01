import LinearMatchedCellContinuity
import PaperDirichletFamilyContinuity
import PaperActualLinearBackground

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open Set Filter RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear
open Geometric Residual LinearInverse ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The coefficients are the literal powers of the same genuine projected
solutions. Their closed-domain norm continuity is derived, and no regularity
of the selected harmonic remainders as parameter families is assumed. -/
theorem projected_coefficients_continuous_of_joint_cells {T : Type*} [TopologicalSpace T]
    {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : T → ℝ) (ξ : T → Fin n → Plane) (z : T → Fin n → ℝ×ℝ)
    (hp : ∀ t, 1 < p t) (hq : ∀ t, 1 < κ t*p t)
    (hpc : Continuous p) (hκc : Continuous κ)
    (hc : ∀ j,
      Continuous (fun w:T×Plane=>matchedCellU (p w.1) (κ w.1) (hp w.1) (hq w.1)
        (ξ w.1) (z w.1) j w.2) ∧
      Continuous (fun w:T×Plane=>matchedCellV (p w.1) (κ w.1) (hp w.1) (hq w.1)
        (ξ w.1) (z w.1) j w.2))
    (RU RV : T → Fin n → Plane → ℝ)
    (hspec : ∀ t, ActualProjectionSpec hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
      (ξ t) (z t) (RU t) (RV t)) :
    ∃ A B : T → closure Ω →ᵇ ℝ, Continuous A ∧ Continuous B ∧
      ∀ t (x : closure Ω),
        A t x=projectedPotentialU hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
          (ξ t) (z t) (RV t) x ∧
        B t x=projectedPotentialV hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
          (ξ t) (z t) (RU t) x := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hU (j:Fin n) : ∃ U:T→closure Ω →ᵇ ℝ, Continuous U ∧ ∀t (x:closure Ω),
      U t x=matchedProjectionU hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
        (ξ t) (z t) (RU t) j x := by
    apply dirichlet_family_closed_continuous hΩ hb hgraph
      (fun t x=>(max (matchedCellV (p t) (κ t) (hp t) (hq t) (ξ t) (z t) j x) 0)^(p t))
    · exact ((hc j).2.max continuous_const).rpow (hpc.comp continuous_fst)
        (fun w=>Or.inr (zero_lt_one.trans (hp w.1)))
    · exact fun t=>(hspec t j).2.2.1.continuousOn
    · exact fun t=>(hspec t j).1
  have hV (j:Fin n) : ∃ V:T→closure Ω →ᵇ ℝ, Continuous V ∧ ∀t (x:closure Ω),
      V t x=matchedProjectionV hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
        (ξ t) (z t) (RV t) j x := by
    apply dirichlet_family_closed_continuous hΩ hb hgraph
      (fun t x=>(max (matchedCellU (p t) (κ t) (hp t) (hq t) (ξ t) (z t) j x) 0)^(κ t*p t))
    · exact ((hc j).1.max continuous_const).rpow ((hκc.mul hpc).comp continuous_fst)
        (fun w=>Or.inr (zero_lt_one.trans (hq w.1)))
    · exact fun t=>(hspec t j).2.2.2.1.continuousOn
    · exact fun t=>(hspec t j).2.1
  choose U hUc hUe using hU
  choose V hVc hVe using hV
  let SU:T→closure Ω →ᵇ ℝ := fun t=>∑j,U j t
  let SV:T→closure Ω →ᵇ ℝ := fun t=>∑j,V j t
  have hSU : Continuous SU := continuous_finsetSum _ (fun j _=>hUc j)
  have hSV : Continuous SV := continuous_finsetSum _ (fun j _=>hVc j)
  have hAE : Continuous (fun w:T×closure Ω=>p w.1*(SV w.1 w.2)^(p w.1-1)) :=
    (hpc.comp continuous_fst).mul
      (((hSV.comp continuous_fst).eval continuous_snd).rpow
        ((hpc.comp continuous_fst).sub continuous_const) (fun w=>Or.inr (sub_pos.mpr (hp w.1))))
  have hBE : Continuous (fun w:T×closure Ω=>(κ w.1*p w.1)*(SU w.1 w.2)^(κ w.1*p w.1-1)) :=
    ((hκc.mul hpc).comp continuous_fst).mul
      (((hSU.comp continuous_fst).eval continuous_snd).rpow
        (((hκc.mul hpc).comp continuous_fst).sub continuous_const)
        (fun w=>Or.inr (sub_pos.mpr (hq w.1))))
  let A:T→closure Ω →ᵇ ℝ := fun t=>BoundedContinuousFunction.mkOfCompact
    (⟨fun x=>p t*(SV t x)^(p t-1),hAE.comp (continuous_const.prodMk continuous_id)⟩:C(closure Ω,ℝ))
  let B:T→closure Ω →ᵇ ℝ := fun t=>BoundedContinuousFunction.mkOfCompact
    (⟨fun x=>(κ t*p t)*(SU t x)^(κ t*p t-1),hBE.comp (continuous_const.prodMk continuous_id)⟩:C(closure Ω,ℝ))
  refine ⟨A,B,closed_family_continuous A hAE,closed_family_continuous B hBE,?_⟩
  intro t x
  have hSUe : SU t x=∑j,matchedProjectionU hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
      (ξ t) (z t) (RU t) j x := by
    change (∑j,U j t) x=_
    rw [BoundedContinuousFunction.sum_apply]
    exact Finset.sum_congr rfl (fun j _=>hUe j t x)
  have hSVe : SV t x=∑j,matchedProjectionV hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
      (ξ t) (z t) (RV t) j x := by
    change (∑j,V j t) x=_
    rw [BoundedContinuousFunction.sum_apply]
    exact Finset.sum_congr rfl (fun j _=>hVe j t x)
  change p t*(SV t x)^(p t-1)=_ ∧ (κ t*p t)*(SU t x)^(κ t*p t-1)=_
  exact ⟨by rw [hSVe]; rfl,by rw [hSUe]; rfl⟩

/-- Uniformly large exponents and the actual shooting interval discharge
the joint-cell premise. This applies directly to the same matching branch. -/
theorem uniform_projected_coefficients_continuous
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u E : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E) :
    ∃ P : ℝ, 0 < P ∧ ∀ (T : Type*) [TopologicalSpace T] (n : ℕ)
      (p κ : T → ℝ) (ξ : T → Fin n → Plane) (z : T → Fin n → ℝ×ℝ),
      Continuous p → Continuous κ → Continuous ξ → Continuous z →
      (∀ t, P ≤ p t) → (∀ t, κ t ∈ Icc k₀ k₁) → (∀ t j, |(z t j).2| ≤ E) →
      ∀ (hp : ∀ t, 1 < p t) (hq : ∀ t, 1 < κ t*p t)
      (RU RV : T → Fin n → Plane → ℝ),
      (∀ t, ActualProjectionSpec hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
        (ξ t) (z t) (RU t) (RV t)) →
      ∃ A B : T → closure Ω →ᵇ ℝ, Continuous A ∧ Continuous B ∧
        ∀ t (x : closure Ω),
          A t x=projectedPotentialU hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
            (ξ t) (z t) (RV t) x ∧
          B t x=projectedPotentialV hΩ hb hgraph (p t) (κ t) (hp t) (hq t)
            (ξ t) (z t) (RU t) x := by
  obtain ⟨P₀,hP₀,hcells⟩ := hJ.uniform_matched_cells_continuous hk₀
  obtain ⟨P₁,hP₁,hshift⟩ := hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro T _ n p κ ξ z hpc hκc hξc hzc hP hκI hz hp hq RU RV hspec
  have hs (t:T) (j:Fin n) := hshift (p t) (κ t) (z t j).2
    ((le_max_right _ _).trans (hP t)) (hκI t) (hz t j)
  exact projected_coefficients_continuous_of_joint_cells hΩ hb hgraph p κ ξ z hp hq hpc hκc
    (hcells T n p κ ξ z hpc hκc hξc hzc
      (fun t=>(le_max_left _ _).trans (hP t)) hκI hs hp hq) RU RV hspec

end PlanarArxiv.Construction
