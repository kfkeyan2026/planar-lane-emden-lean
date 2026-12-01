import PaperAnnulusPolygonEnergy
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

theorem disjoint_core_peaks_injective {k:ℕ} {f:E→ℝ} {c x:Fin k→E} {ρ:ℝ}
    (hρ:0<ρ)(hsep:∀i j,i≠j→Disjoint (ball (c i) (4*ρ)) (ball (c j) (4*ρ)))
    (hx:∀i,CoreLocalPeak f (c i) ρ (x i)):Function.Injective x:=by
  intro i j he
  by_contra hij
  have hi:x i∈ball (c i) (4*ρ):=ball_subset_ball (by linarith) (hx i).inside
  have hj:x i∈ball (c j) (4*ρ):=by
    rw [he]
    exact ball_subset_ball (by linarith) (hx j).inside
  exact Set.disjoint_left.1 (hsep i j hij) hi hj

variable {k:ℕ} [NeZero k] {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

/-- The actual local maxima in the separated physical cores form
injective enumerations for both components, with one uniform height rate. -/
theorem PolygonBranch.enumerated_local_peaks (S:PolygonBranch k hr hrb hg k₀ k₁)
    (hk₀:0<k₀)(hk:k₀≤k₁):
    ∃T C:ℝ,S.threshold≤T ∧0<C ∧∀p (hp:S.threshold≤p),T≤p→∀κ:Icc k₀ k₁,
      ∃xU xV:Fin k→E,Function.Injective xU ∧Function.Injective xV ∧∀i:Fin k,
        let Z:=S.solution p hp κ
        CoreLocalPeak Z.u (polygon (S.radius p hp κ).val i) S.family.ρ (xU i) ∧
        CoreLocalPeak Z.v (polygon (S.radius p hp κ).val i) S.family.ρ (xV i) ∧
        |Z.u (xU i)-Real.exp (1/(1+(κ:ℝ)))|+
          |Z.v (xV i)-Real.exp ((κ:ℝ)/(1+(κ:ℝ)))|≤C*(1+Real.log p)/p:=by
  classical
  obtain ⟨T,C,hT,hC,hpeaks⟩:=S.local_peaks hk₀ hk
  refine ⟨T,C,hT,hC,?_⟩
  intro p hp hpT κ
  choose xU xV hU hV herr using hpeaks p hp hpT κ
  have hsep:∀i j,i≠j→Disjoint
      (ball (polygon (S.radius p hp κ).val i) (4*S.family.ρ))
      (ball (polygon (S.radius p hp κ).val j) (4*S.family.ρ)):=
    S.family.separated (S.center hp κ) (S.center hp κ).property
  exact ⟨xU,xV,disjoint_core_peaks_injective S.family.constants.1 hsep hU,
    disjoint_core_peaks_injective S.family.constants.1 hsep hV,fun i=>⟨hU i,hV i,herr i⟩⟩

/-- All three assertions concern the identical positive polygon solution
family; strict energy, uniform leading energy and actual local maxima. -/
structure PolygonBranch.PaperConclusion (S:PolygonBranch k hr hrb hg k₀ k₁):Prop where
  strict_energy:∃T:ℝ,S.threshold≤T ∧∀p (hp:S.threshold≤p),T≤p→∀κ:Icc k₀ k₁,
    solutionEnergy (S.solution p hp κ)<(k:ℝ)*minimumEnergy (annulusDomain r b hr hrb) p ((κ:ℝ)*p)
  uniform_energy:∀ε:ℝ,0<ε→∃T:ℝ,S.threshold≤T ∧∀p (hp:S.threshold≤p),T≤p→∀κ:Icc k₀ k₁,
    |P p ((κ:ℝ)*p)*solutionEnergy (S.solution p hp κ)-atomMass*(k:ℝ)|<ε ∧
    |solutionEnergy (S.solution p hp κ)/minimumEnergy (annulusDomain r b hr hrb) p ((κ:ℝ)*p)-(k:ℝ)|<ε
  local_peaks:∃T C:ℝ,S.threshold≤T ∧0<C ∧∀p (hp:S.threshold≤p),T≤p→∀κ:Icc k₀ k₁,
    ∃xU xV:Fin k→E,Function.Injective xU ∧Function.Injective xV ∧∀i:Fin k,
      let Z:=S.solution p hp κ
      CoreLocalPeak Z.u (polygon (S.radius p hp κ).val i) S.family.ρ (xU i) ∧
      CoreLocalPeak Z.v (polygon (S.radius p hp κ).val i) S.family.ρ (xV i) ∧
      |Z.u (xU i)-Real.exp (1/(1+(κ:ℝ)))|+
        |Z.v (xV i)-Real.exp ((κ:ℝ)/(1+(κ:ℝ)))|≤C*(1+Real.log p)/p

end PlanarArxiv.AnnularGreen
