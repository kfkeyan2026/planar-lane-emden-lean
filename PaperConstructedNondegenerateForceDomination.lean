import ConstructedNondegenerateMatrix
import ConstructedNondegenerateForceDomination
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import ConstructedNondegenerateNativeCoordinates
import PaperReducedForceGramCoordinates
import PaperUniqueReducedZeroFamilyAPI

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Matching ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- At each fixed p and kappa, the exact force is bounded by the actual
multiplier vector on the entire compact configuration set. The matrix bound
is obtained from the actual translation Gram theorem. -/
theorem actual_force_multiplier_domination {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m η Ccorr C:ℝ}
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hρ:0 < ρ) (hH:0 ≤ H)
    (hCg:0 ≤ Cg) (hm:2 < m) (hη:0 < η) (hCc:0 ≤ Ccorr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hcut:∀s,2*ρ ≤ s→χ s=0) :
    ∃P:ℝ,0 < P ∧∀p≥P,∀κ:Icc k₀ k₁,∃D:ℝ,0 ≤ D ∧
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀ξ:K,‖A.ambientForce κ ξ‖ ≤ D*‖A.c (κ,ξ)‖ := by
  classical
  obtain ⟨P,hP,hGram⟩:=actual_nonlinear_gram_uniform_entries
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hg) (K:=K) (m:=m) (η:=η) (C:=Ccorr)
    hk₀ hk hH hρ hCg hCg hm hη hCc hχ hnear hχ01 hcut (by norm_num : (0:ℝ)<1)
  refine ⟨P,hP,?_⟩
  intro p hp κ
  have hp0:0 < p:=hP.trans_le hp
  let s:=p*Real.exp (-(p*concentrationRate κ+H))
  have hs:0 < s:=mul_pos hp0 (Real.exp_pos _)
  let B:=|canonicalTranslationGram κ|+1
  have hB:0 ≤ B:=by dsimp only [B]; positivity
  let nrm:=p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)
  let D:=‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*|nrm| *(2*B/s)
  have hD:0 ≤ D:=by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro A ξ
  let d:=A.d (κ,ξ)
  let a:=A.a (κ,ξ)
  have hdp:d.p=p:=A.hdp _
  have hdk:d.κ=κ:=A.hdk _
  have hdx:d.ξ=ξ:=A.hdx _
  have hdi:∀i,ball (d.ξ i) (4*ρ)⊆Ω:=by rw [hdx]; exact hinside ξ ξ.property
  have hds:∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)):=by
    rw [hdx]; exact hsep ξ ξ.property
  have hgb (i:Fin N) (l j:Fin 2):|actualNonlinearTranslationGram d χ a i l j| ≤ B:=by
    have hh:=hGram d (by simpa only [hdp] using hp) hdi a i l j
    have he:=abs_add_le (actualNonlinearTranslationGram d χ a i l j-
      (if l=j then canonicalTranslationGram d.κ else 0))
      (if l=j then canonicalTranslationGram d.κ else 0)
    rw [sub_add_cancel] at he
    have hi:|(if l=j then canonicalTranslationGram d.κ else 0)| ≤ |canonicalTranslationGram κ|:=by
      split_ifs
      · rw [hdk]
      · simpa only [abs_zero] using (abs_nonneg (canonicalTranslationGram (κ:ℝ)))
    dsimp only [B]
    linarith
  let F:=fun i=>nonlinearForce d.p (d.κ*d.p) (fun x=>d.sumU x+a.φ x)
    (fun x=>d.sumV x+a.ψ x) (d.ξ i) (3*ρ)
  have hf (i:Fin N) (j:Fin 2):|F i j| ≤ (2*B/s)*‖a.c‖:=by
    have he:=actual_force_normalized_coordinate hρ hχ hnear hcut hdi hds a i j
    have hsj:s ≤ d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)):=by
      rw [hdp,hdk]
      apply mul_le_mul_of_nonneg_left _ hp0.le
      apply Real.exp_le_exp.mpr
      have hh:=(abs_le.mp (d.hz i).1).2
      linarith
    have hsum:|∑l:Fin 2,a.c (i,l)*actualNonlinearTranslationGram d χ a i l j| ≤ 2*B*‖a.c‖:=by
      calc
        _ ≤ ∑l:Fin 2,|a.c (i,l)*actualNonlinearTranslationGram d χ a i l j|:=Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑_l:Fin 2,‖a.c‖*B:=by
          apply Finset.sum_le_sum
          intro l _
          rw [abs_mul]
          exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a.c (i,l))
            (hgb i l j) (abs_nonneg _) (norm_nonneg _)
        _ = _:=by simp only [Fin.sum_univ_two]; ring
    have habs:s*|F i j| ≤ 2*B*‖a.c‖:=by
      calc
        _ ≤ (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*|F i j|:=
          mul_le_mul_of_nonneg_right hsj (abs_nonneg _)
        _ = |∑l:Fin 2,a.c (i,l)*actualNonlinearTranslationGram d χ a i l j|:=by
          have ht:=congrArg abs he
          have hdp0:0 < d.p:=by rw [hdp]; exact hp0
          simpa only [abs_mul,abs_of_pos hdp0,abs_of_pos (Real.exp_pos _),abs_neg] using ht
        _ ≤ _:=hsum
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm s] using habs)
  have hflat:‖fun ν:Fin N×Fin 2=>F ν.1 ν.2‖ ≤ (2*B/s)*‖a.c‖:=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun ν=>by simpa only [Real.norm_eq_abs] using hf ν.1 ν.2)
  have hFn:‖F‖ ≤ ‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*((2*B/s)*‖a.c‖):=by
    exact ((nativeConfigurationCoordinates N).toContinuousLinearMap.le_opNorm
      (fun ν=>F ν.1 ν.2)).trans (mul_le_mul_of_nonneg_left hflat (norm_nonneg _))
  rw [←A.normalizedForce_eq_ambientForce]
  have hFe:A.normalizedForce (κ,ξ)=nrm • F:=by
    funext i
    dsimp only [ActualC1ReducedFamily.normalizedForce,nrm,F,Pi.smul_apply]
    rw [hdp,hdk,hdx]
  rw [hFe]
  rw [norm_smul,Real.norm_eq_abs]
  have hc:a.c=A.c (κ,ξ):=(A.ha _).2.2
  calc
    _ ≤ |nrm| *(‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*((2*B/s)*‖a.c‖)):=
      mul_le_mul_of_nonneg_left hFn (abs_nonneg _)
    _ = _:=by rw [hc]; dsimp only [D]; ring

end PlanarArxiv.Construction
