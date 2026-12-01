import ConstructedNondegenerateMomentInvertible
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateMomentOperator
import PaperReducedActualGramUniform

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate RadialPower.TransportCorrection RadialPower.Nondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Residual.Spatial Matching
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual ordinary-tangent moment matrix is a continuous linear
equivalence. Its row scaling, nonzero scalar limit and vanishing error all
come from the actual translation Gram and the proved transport estimates. -/
theorem actual_tangent_moment_equiv {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc Cd Ca:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ ζ:ℝ→ℝ} (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone:∀s,0 ≤ s → s ≤ ρ → χ s=1) (hχcut:∀s,2*ρ ≤ s → χ s=0)
    (hM:0 < M) (hCc:0 ≤ Cc) (hCd:0 ≤ Cd) (hCa:0 ≤ Ca)
    (hζ:ContDiff ℝ ∞ ζ) (hone:∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1)
    (hcut:∀s,7*ρ/2 ≤ s → ζ s=0) :
    ∃P:ℝ,0 < P ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀a:ActualNonlinearCorrection d χ η Ca,
      ∀D:(ν:Fin N×Fin 2)→ActualTransportDifferentialData d χ a ν.1 ν.2,
      let ε:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      (∀ν,‖(D ν).w 0‖ ≤ M*ε) → (∑j,|a.c j|) ≤ Cc*ε/d.p →
      (∀ν,TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq (D ν).Z (D ν).RU (D ν).RV ζ d.ξ
        (configurationCoordinateDirection ν.1 ν.2) χ m σ η Cd) →
      ∃E0:(Fin N×Fin 2→ℝ)≃L[ℝ](Fin N×Fin 2→ℝ),∀t μ,
        E0 t μ=∑ν,actualTangentMoment d χ (dataTangentU (D ν)) (dataTangentV (D ν)) μ.1 μ.2*t ν := by
  classical
  have hχb:∀s,|χ s| ≤ 1:=fun s=>by rw [abs_of_nonneg (hχ01 s).1]; exact (hχ01 s).2
  obtain ⟨Pm,Cb,hPm,hCb,hMom⟩:=actual_tangent_moment_uniform_error
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hχone hχcut hM hCc hCd hζ hone hcut
  obtain ⟨c,hc,hgap⟩:=canonicalTranslationGram_compact_gap (K:=Icc k₀ k₁)
    isCompact_Icc (fun κ hκ=>hk₀.trans_le hκ.1)
  let n:ℝ:=Fintype.card (Fin N×Fin 2)
  have hn:0 ≤ n:=Nat.cast_nonneg _
  let e:ℝ:=c/(2*n+2)
  have he:0 < e:=div_pos hc (by positivity)
  have hne:n*e < c:=by
    dsimp only [e]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2*n+2)).mpr
    nlinarith
  obtain ⟨Pg,hPg,hGram⟩:=actual_nonlinear_gram_uniform_entries
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hg) (K:=K) (m:=m) (η:=η) (C:=Ca)
    hk₀ hk hH hρ hCg hCr (by linarith) hη hCa (hχ.of_le (by norm_num)) hnear hχ01 hχcut
    (half_pos he)
  let P:=max Pm (max Pg (2*Cb/e))
  refine ⟨P,hPm.trans_le (le_max_left _ _),?_⟩
  intro d hp a D ε hw hcoeff hdata
  have hpm:Pm ≤ d.p:=(le_max_left _ _).trans hp
  have hpg:Pg ≤ d.p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpe:2*Cb/e ≤ d.p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hp0:0 < d.p:=zero_lt_one.trans d.hp
  have hsmall:Cb/d.p ≤ e/2:=by
    apply (div_le_iff₀ hp0).mpr
    have hh:=(div_le_iff₀ he).mp hpe
    nlinarith
  let matrix:=fun μ ν:Fin N×Fin 2=>actualTangentMoment d χ (dataTangentU (D ν)) (dataTangentV (D ν)) μ.1 μ.2
  let w:=fun μ:Fin N×Fin 2=>d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z μ.1).1))
  let gram:=fun μ ν:Fin N×Fin 2=>if ν.1=μ.1 then actualNonlinearTranslationGram d χ a μ.1 μ.2 ν.2 else 0
  have hgm (μ ν:Fin N×Fin 2):
      |gram μ ν-(if μ=ν then canonicalTranslationGram d.κ else 0)| ≤ e/2:=by
    rcases μ with ⟨j,h⟩
    rcases ν with ⟨i,k⟩
    by_cases hij:i=j
    · subst i
      simpa only [gram,ite_true,Prod.mk.injEq,true_and] using
        hGram d hpg (hinside d.ξ d.hξ) a j h k
    · have hpair:(j,h)≠(i,k):=fun hh=>hij (congrArg Prod.fst hh).symm
      simp only [gram,if_neg hij,if_neg hpair,sub_self,abs_zero]
      exact (half_pos he).le
  have hmat (μ ν:Fin N×Fin 2):
      |w μ*matrix μ ν-(if μ=ν then -canonicalTranslationGram d.κ else 0)| ≤ e:=by
    have hmom:|w μ*matrix μ ν+gram μ ν| ≤ e/2:=
      (hMom d hpm Ca a ν.1 ν.2 (D ν) (hw ν) hcoeff (hdata ν) μ.1 μ.2).trans hsmall
    have hde:w μ*matrix μ ν-(if μ=ν then -canonicalTranslationGram d.κ else 0)=
        (w μ*matrix μ ν+gram μ ν)-(gram μ ν-(if μ=ν then canonicalTranslationGram d.κ else 0)):=by
      by_cases hh:μ=ν <;> simp only [hh,ite_true,ite_false] <;> ring
    rw [hde]
    exact (abs_sub _ _).trans (by linarith [hgm μ ν])
  have hscalar:n*e < |-canonicalTranslationGram d.κ|:=by
    have hg0:=hgap d.κ d.hκ
    rw [abs_neg,abs_of_nonpos (by linarith : canonicalTranslationGram d.κ ≤ 0)]
    linarith
  exact exists_row_scaled_matrix_equiv matrix w (fun μ=>(mul_pos hp0 (Real.exp_pos _)).ne')
    he.le hscalar hmat

end PlanarArxiv.Construction
