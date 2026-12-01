import PaperTwoByTwoGramBound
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

/-- Reverse norm domination from the actual uniform Gram gap. -/
theorem actual_multiplier_force_domination {N:ℕ} {Ω:Set E}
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
      ∀ξ:K,‖A.c (κ,ξ)‖ ≤ D*‖A.ambientForce κ ξ‖ := by
  classical
  obtain ⟨c,hc,hgap⟩ := canonicalTranslationGram_compact_gap
    (K:=Icc k₀ k₁) isCompact_Icc (fun κ hκ => hk₀.trans_le hκ.1)
  obtain ⟨P,hP,hGram⟩ := actual_nonlinear_gram_uniform_entries
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hg) (K:=K) (m:=m) (η:=η) (C:=Ccorr)
    hk₀ hk hH hρ hCg hCg hm hη hCc hχ hnear hχ01 hcut (show 0<c/4 by positivity)
  refine ⟨P,hP,?_⟩
  intro p hp κ
  have hp0 : 0<p := hP.trans_le hp
  have hco := canonical_outer_coefficients_pos (hk₀.trans_le κ.property.1)
  let nrm := p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)
  have hn : 0<nrm := div_pos (sq_pos_of_pos hp0) (mul_pos hco.1 hco.2)
  let S := p*Real.exp (-(p*concentrationRate κ-H))
  have hS : 0<S := mul_pos hp0 (Real.exp_pos _)
  let D := (2/c)*(2*(S/nrm))
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨D,hD,?_⟩
  intro A ξ
  let d := A.d (κ,ξ)
  let a := A.a (κ,ξ)
  have hdp : d.p=p := A.hdp _
  have hdk : d.κ=κ := A.hdk _
  have hdx : d.ξ=ξ := A.hdx _
  have hdi : ∀i,ball (d.ξ i) (4*ρ)⊆Ω := by rw [hdx];exact hinside ξ ξ.property
  have hds : ∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)) := by
    rw [hdx];exact hsep ξ ξ.property
  let F := fun i => nonlinearForce d.p (d.κ*d.p) (fun x=>d.sumU x+a.φ x)
    (fun x=>d.sumV x+a.ψ x) (d.ξ i) (3*ρ)
  have hFe : nrm • F=A.ambientForce κ ξ := by
    rw [←A.normalizedForce_eq_ambientForce]
    funext i
    dsimp only [ActualC1ReducedFamily.normalizedForce,nrm,F,Pi.smul_apply]
    rw [hdp,hdk,hdx]
  have hF (i:Fin N) (j:Fin 2) : |F i j| ≤ ‖A.ambientForce κ ξ‖/nrm := by
    have he : nrm*F i j=A.ambientForce κ ξ i j := by
      simpa only [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul] using
        congrArg (fun f:Fin N→E => f i j) hFe
    have hcoord : |A.ambientForce κ ξ i j| ≤ ‖A.ambientForce κ ξ i‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A.ambientForce κ ξ i) j
    have hbound : |A.ambientForce κ ξ i j| ≤ ‖A.ambientForce κ ξ‖ :=
      hcoord.trans (norm_le_pi_norm (A.ambientForce κ ξ) i)
    apply (le_div_iff₀ hn).mpr
    calc
      |F i j| * nrm = |nrm*F i j| := by rw [abs_mul,abs_of_pos hn,mul_comm]
      _ = _ := congrArg abs he
      _ ≤ _ := hbound
  have hb (i:Fin N) (j:Fin 2) :
      |∑l:Fin 2,a.c (i,l)*actualNonlinearTranslationGram d χ a i l j|
        ≤ (S/nrm)*‖A.ambientForce κ ξ‖ := by
    have hs : d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)) ≤ S := by
      rw [hdp,hdk]
      apply mul_le_mul_of_nonneg_left _ hp0.le
      apply Real.exp_le_exp.mpr
      have hh := (abs_le.mp (d.hz i).1).1
      linarith
    have hp' : 0<d.p := by rw [hdp];exact hp0
    have he := congrArg abs (actual_force_normalized_coordinate hρ hχ hnear hcut hdi hds a i j)
    change |d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))*F i j|=_ at he
    rw [abs_mul,abs_mul,abs_of_pos hp',abs_of_pos (Real.exp_pos _),abs_neg] at he
    calc
      _ = (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))*|F i j| := he.symm
      _ ≤ S*(‖A.ambientForce κ ξ‖/nrm) :=
        mul_le_mul hs (hF i j) (abs_nonneg _) hS.le
      _ = _ := by ring
  have hrow (i:Fin N) : |a.c (i,0)|+|a.c (i,1)| ≤ D*‖A.ambientForce κ ξ‖ := by
    have hm := two_by_two_negative_scalar_l1_bound hc (hgap d.κ d.hκ)
      (actualNonlinearTranslationGram d χ a i)
      (hGram d (by simpa only [hdp] using hp) hdi a i) (fun j=>a.c (i,j))
    have hs := add_le_add (hb i 0) (hb i 1)
    calc
      _ ≤ _ := hm
      _ ≤ (2/c)*((S/nrm)*‖A.ambientForce κ ξ‖+(S/nrm)*‖A.ambientForce κ ξ‖) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by dsimp [D];ring
  have he : a.c=A.c (κ,ξ) := (A.ha _).2.2
  rw [←he]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg _))).mpr
  intro ν
  rw [Real.norm_eq_abs]
  rcases ν with ⟨i,j⟩
  fin_cases j
  · change |a.c (i,0)|≤D*‖A.ambientForce κ ξ‖
    linarith [hrow i,abs_nonneg (a.c (i,1))]
  · change |a.c (i,1)|≤D*‖A.ambientForce κ ξ‖
    linarith [hrow i,abs_nonneg (a.c (i,0))]

end PlanarArxiv.Construction
