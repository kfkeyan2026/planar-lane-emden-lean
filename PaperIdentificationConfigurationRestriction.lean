import PaperUniqueReducedZeroCanonicalC1
import PaperUniqueReducedZeroOriginalFamily

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
open RadialPower.ReducedEquations RadialPower.ProjectionCell RadialPower.Matching
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry RadialPower RadialPower.ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)
theorem configuration_error_mono {X Y ι:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]
    {J K:Set X} (hsub:J⊆K) (hK:IsCompact K) {F G:X→ι→Y}
    (hF:∀x∈K,ContDiffAt ℝ 1 F x) (hG:∀x∈K,ContDiffAt ℝ 1 G x):
    configurationC1Error J F G≤configurationC1Error K F G:=by
  have H (g:X→ℝ) (hc:ContinuousOn g K):
      sSup (insert 0 (g '' J)) ≤ sSup (insert 0 (g '' K)):=
    csSup_le_csSup ((hK.bddAbove_image hc).insert 0) (insert_nonempty _ _)
      (insert_subset_insert (image_mono hsub))
  apply add_le_add
  · exact H _ (fun x hx=>((hF x hx).continuousAt.sub (hG x hx).continuousAt).norm.continuousWithinAt)
  · exact H _ (fun x hx=>(((hF x hx).continuousAt_fderiv (by norm_num)).sub
      ((hG x hx).continuousAt_fderiv (by norm_num))).norm.continuousWithinAt)

variable {N:ℕ} {Ω:Set E} {ho:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg m η M C p:ℝ}
  {χ:ℝ→ℝ} {K J:Set (Fin N→E)}

def ActualC1ReducedFamily.restrictTo
    (A:ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C p χ K)
    (h: J⊆K) (hK:IsCompact K)
    (hG:∀x∈K,ContDiffAt ℝ 1 (canonicalInteractionGradient ho hb hg) x):
    ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C p χ J:=by
  let j:Icc k₀ k₁×J→Icc k₀ k₁×K:=fun t=>(t.1,⟨t.2.val,h t.2.property⟩)
  have hj:Continuous j:=continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let d (t:Icc k₀ k₁×J):ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cg m J:=
    { A.d (j t) with hξ:=by rw [A.hdx];exact t.2.property }
  let b (t:Icc k₀ k₁×J):ActualNonlinearCorrection (d t) χ η M:=
    let z:=A.a (j t)
    ⟨z.φ,z.ψ,z.c,z.hφ,z.hψ,z.hφzero,z.hψzero,z.horth,z.small,z.multiplierSmall,
      z.poissonU,z.poissonV,z.correctedU_C1,z.correctedV_C1,z.correctedU_zero,z.correctedV_zero⟩
  let f:=fun t:Icc k₀ k₁×K=>
    (p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) •
      (fun i:Fin N=>nonlinearForce p ((t.1:ℝ)*p)
        (fun x=>(A.d t).sumU x+(A.a t).φ x) (fun x=>(A.d t).sumV x+(A.a t).ψ x)
        ((t.2:Fin N→E) i) (3*ρ))
  have hf:Continuous f:=A.joint_normalized_continuous
  exact {
    d:=d, z:=A.z ∘ j, c:=A.c ∘ j, a:=b
    hdp:=fun t=>A.hdp (j t), hdk:=fun t=>A.hdk (j t), hdx:=fun t=>A.hdx (j t)
    htube:=fun t=>A.htube (j t), hz:=A.hz.comp hj, hc:=A.hc.comp hj, ha:=fun t=>A.ha (j t)
    uf:=A.uf,vf:=A.vf,hfields:=fun κ ξ=>A.hfields κ (j (κ,ξ)).2,hforce:=fun κ ξ=>A.hforce κ (j (κ,ξ)).2
    joint_normalized_continuous:=by change Continuous (f ∘ j);exact hf.comp hj
    normalized_C1:=fun κ ξ hx=>A.normalized_C1 κ ξ (h hx)
    normalized_error:=fun κ=>(configuration_error_mono h hK (A.normalized_C1 κ) hG).trans (A.normalized_error κ)
    solution_C1_continuous:=fun t ε hε=>(hj.tendsto t).eventually (A.solution_C1_continuous (j t) ε hε) }

end PlanarArxiv.Construction
