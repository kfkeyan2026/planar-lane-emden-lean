import PaperMorseScalarEigenfunction
import PaperMorseActualRelativeIndex
import PaperMorsePathConstancy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary PaperRelativeIndex InertiaStability
local notation "E" => PlanarPDE.Plane

/-- The negative space of the actual nondegenerate scalar Hessian has a
true finite orthonormal eigenbasis for the compact weighted energy operator.
No finite spectral splitting is assumed in this statement. -/
theorem scalar_negative_eigenbasis (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p:ℝ} (hp:2≤p) (Z:Solution D p p) (hker:ClassicalNondegenerate D Z):
    ∃d:ℕ,∃μ:Fin d→ℝ,∃g:Fin d→Energy D.isOpen,
      IsGreatest (negativeDimensions (physicalQ D Z hp hp)) d ∧
      Orthonormal ℝ g ∧
      (∀i,1<μ i ∧weightU D Z hp (g i)=μ i • g i) ∧
      (∀s:Energy D.isOpen,(∀i,inner ℝ (g i) s=0)→s≠0→0<physicalQ D Z hp hp s):=by
  classical
  let W:=weightU D Z hp
  let F:Energy D.isOpen→L[ℝ]Energy D.isOpen:=1-W
  have hFker:∀s,F s=0→s=0:=by
    have hh:=actual_schur_kernel_zero D hg hp hp Z hker
    change ∀s,groundStateSchur D Z hp hp s=0→s=0 at hh
    rwa[scalar_schur_operator D hp Z] at hh
  have hWsym:W.IsSymmetric:=(weights_selfAdjoint D Z hp hp).2.isSymmetric
  obtain ⟨N,hfin,_,hNF,_,ε,δ,hε,hδ,hneg,hpos⟩:=
    PaperPositiveGap.exists_coercive_orthogonal_split (-W)
      ((weights_compact D Z hp hp hg).2.neg) F
      (fun x=>by change x-W x=x+ -W x; exact sub_eq_add_neg x (W x))
      (by
        intro x y
        simp only[neg_apply,inner_neg_left,inner_neg_right]
        exact congrArg Neg.neg (hWsym x y)) hFker
  let :FiniteDimensional ℝ N:=hfin
  let :CompleteSpace N:=FiniteDimensional.complete ℝ N
  have hNW:∀x∈N,W x∈N:=by
    intro x hx
    have hh:=N.sub_mem hx (hNF x hx)
    have he:x-F x=W x:=by
      change x-(x-W x)=W x
      abel
    rwa[he] at hh
  let WN:N→L[ℝ]N:=W.restrict hNW
  have hWN:WN.IsSymmetric:=hWsym.restrict_invariant hNW
  let d:=Module.finrank ℝ N
  let b:OrthonormalBasis (Fin d) ℝ N:=hWN.eigenvectorBasis rfl
  let μ:Fin d→ℝ:=hWN.eigenvalues rfl
  let g:Fin d→Energy D.isOpen:=fun i=>b i
  have he(i:Fin d):W (g i)=μ i • g i:=
    congrArg (fun z:N=>(z:Energy D.isOpen)) (hWN.apply_eigenvectorBasis rfl i)
  have hgo:Orthonormal ℝ g:=b.orthonormal.comp_linearIsometry N.subtypeₗᵢ
  have hμ(i:Fin d):1<μ i:=by
    have hn:=hneg (g i) (b i).property
    change inner ℝ ((1-W) (g i)) (g i)≤ -(ε*‖g i‖^2) at hn
    simp only[sub_apply,one_apply_eq_self,inner_sub_left,he i,inner_smul_left,
      RCLike.conj_to_real,real_inner_self_eq_norm_sq,hgo.norm_eq_one i] at hn
    norm_num at hn
    linarith
  have hi:IsGreatest (negativeDimensions (fun s=>inner ℝ (F s) s)) d:=by
    have hn:StrictlyNegative F N:=by
      intro x hx hx0
      exact (hneg x hx).trans_lt (neg_neg_of_pos (mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hx0))))
    have hp':StrictlyPositive F N.orthogonal:=by
      intro x hx hx0
      exact (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hx0))).trans_le (hpos x hx)
    refine ⟨⟨N,hn,rfl⟩,?_⟩
    rintro e ⟨V,hV,rfl⟩
    exact (finiteDimensional_and_finrank_le_of_strictlyNegative hp' hV).2
  have hf:physicalQ D Z hp hp=fun s=>inner ℝ (F s) s:=by
    funext s
    rw[physicalQ_eq_schur,scalar_schur_operator D hp Z]
  refine ⟨d,μ,g,?_,hgo,fun i=>⟨hμ i,he i⟩,?_⟩
  · rwa[hf]
  · intro s hs hs0
    have ho:s∈N.orthogonal:=by
      apply (Submodule.mem_orthogonal N s).mpr
      intro x hx
      have hsum:=b.sum_repr ⟨x,hx⟩
      have hxsum:x=∑i,(b.repr ⟨x,hx⟩ i) • g i:=by
        simpa only[Submodule.coe_sum,Submodule.coe_smul] using
          (congrArg (fun z:N=>(z:Energy D.isOpen)) hsum).symm
      rw[hxsum,sum_inner]
      apply Finset.sum_eq_zero
      intro i hi
      rw[inner_smul_left,hs i]
      simp
    rw[hf]
    exact (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hs0))).trans_le (hpos s ho)

end PlanarArxiv.GroundStateEnergy
