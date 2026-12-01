import PaperLogNormalizedKernel
import PaperLogPotentialCompactOperator
import ArxivCompactInverse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.LogInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "B" => (E →ᵇ ℝ)
local notation "X" => (B × B)

theorem limit_weighted_estimate {s m C:ℝ}
    (hs:s∈finiteMassParameters globalSolution) (hm:2 < m) (hC:0 ≤ C)
    (hU:∀z,|radialCoefficientU s z| ≤ C*(1+‖z‖)^(-m))
    (hV:∀z,|radialCoefficientV s z| ≤ C*(1+‖z‖)^(-m)) :
    ∃K:X→L[ℝ]X,IsCompactOperator K ∧
      (∀ (f:X) y,(K f).1 y=bridgePotential (fun z=>radialCoefficientV s z*(ell z*f.2 z)) y/ell y ∧
        (K f).2 y=bridgePotential (fun z=>radialCoefficientU s z*(ell z*f.1 z)) y/ell y) ∧
      ∃D:ℝ,0 < D ∧ ∀f:X,f.1 0=0 → f.2 0=0 →
        ‖f‖ ≤ D*(‖f-K f‖+‖bridgeGradient (fun z=>radialCoefficientU s z*(ell z*f.1 z))‖) := by
  obtain ⟨hcu,hcv⟩:=radial_coefficients_C1 s
  obtain ⟨U,hu,hUc⟩:=exists_compact_logPotentialOperator m C hm hC _ hcu.continuous.aestronglyMeasurable hU
  obtain ⟨V,hv,hVc⟩:=exists_compact_logPotentialOperator m C hm hC _ hcv.continuous.aestronglyMeasurable hV
  obtain ⟨A,hA⟩:=gradientObservation_exists m C hm hC _ hcu.continuous.aestronglyMeasurable hU
  let F:=ContinuousLinearMap.fst ℝ B B
  let S:=ContinuousLinearMap.snd ℝ B B
  let K: X→L[ℝ]X:=(V.comp S).prod (U.comp F)
  have hK:IsCompactOperator K:=by
    have h1: IsCompactOperator ((ContinuousLinearMap.inl ℝ B B).comp (V.comp S)):=
      (hVc.comp_clm S).clm_comp (ContinuousLinearMap.inl ℝ B B)
    have h2: IsCompactOperator ((ContinuousLinearMap.inr ℝ B B).comp (U.comp F)):=
      (hUc.comp_clm F).clm_comp (ContinuousLinearMap.inr ℝ B B)
    have he : (K:X→X)=(fun x=>(ContinuousLinearMap.inl ℝ B B) (V (S x))+
        (ContinuousLinearMap.inr ℝ B B) (U (F x))) := by
      funext x
      apply Prod.ext <;> simp [K]
    rw [he]
    exact h1.add h2
  let ev:B→L[ℝ]ℝ:=BoundedContinuousFunction.evalCLM ℝ 0
  let J:X→L[ℝ](ℝ×(ℝ×E)):=(ev.comp F).prod ((ev.comp S).prod (A.comp F))
  have hJ (f:X):J f=(f.1 0,f.2 0,bridgeGradient (fun z=>radialCoefficientU s z*(ell z*f.1 z))) := by
    change (_,_,A f.1)=_
    rw [hA]
    rfl
  have hfix:∀f:X,K f=f → J f=0 → f=0:=by
    intro f he hj
    rw [hJ] at hj
    change (_,_,_)=(0,0,0) at hj
    obtain ⟨hf0,hg0,ha0⟩:=Prod.mk.inj hj |>.imp_right Prod.mk.inj
    apply Prod.ext
    all_goals
      obtain ⟨hf,hg⟩:=normalized_log_kernel_zero hs hm hC hU hV f.1 f.2
        (fun y=>(congrArg (fun w:X=>w.1 y) he).symm.trans (hv _ _))
        (fun y=>(congrArg (fun w:X=>w.2 y) he).symm.trans (hu _ _)) hf0 hg0 ha0
    · exact hf
    · exact hg
  obtain ⟨D,hD,hbound⟩:=PlanarArxiv.compact_inverse_estimate K J hK hfix
  refine ⟨K,hK,fun f y=>⟨hv _ _,hu _ _⟩,D,hD,?_⟩
  intro f hf hg
  have h:=hbound f
  rw [hJ,hf,hg] at h
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),max_self] using h

end PlanarArxiv.LogInverse
