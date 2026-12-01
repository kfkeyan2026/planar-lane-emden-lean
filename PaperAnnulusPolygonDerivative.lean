import PaperAnnulusPolygonSigns
import PaperReducedInteractionDifferentiation
import ReducedGradientNorm
import Mathlib.Analysis.Calculus.FDeriv.Pi

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped BigOperators Topology RealInnerProductSpace
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary
open PlanarArxiv.Construction RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

private theorem partial_gradient_sum {N:ℕ} {f:(Fin N→E)→ℝ} {ξ:Fin N→E} (hf:DifferentiableAt ℝ f ξ)
    (v:Fin N→E):
    (∑i,inner ℝ (DeGiorgi.smoothGradField (fun x=>f (Function.update ξ i x)) (ξ i)) (v i))=
      fderiv ℝ f ξ v:=by
  classical
  have hpart (i:Fin N):inner ℝ (DeGiorgi.smoothGradField (fun x=>f (Function.update ξ i x)) (ξ i)) (v i)=
      fderiv ℝ f ξ (Pi.single i (v i)):=by
    rw [smoothGradField_eq_gradient,inner_gradient_left]
    have hup:=hasFDerivAt_update (𝕜:=ℝ) ξ (i:=i) (ξ i)
    have hd:DifferentiableAt ℝ f (Function.update ξ i (ξ i)):=by simpa only [Function.update_eq_self] using hf
    have hder:=(hd.hasFDerivAt.comp (ξ i) hup).fderiv
    change fderiv ℝ (f∘Function.update ξ i) (ξ i) (v i)=_
    rw [hder,ContinuousLinearMap.comp_apply,Function.update_eq_self]
    congr 1
    funext j
    by_cases h:j=i
    · subst j;simp
    · simp [Pi.single_eq_of_ne h]
  simp_rw [hpart]
  rw [←map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem canonical_energy_differentiable {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {ξ:Fin N→E}
    (hξ:ξ∈admissibleConfigurations N D.region):
    DifferentiableAt ℝ (Construction.canonicalInteractionEnergy D.isOpen (D.compact.isBounded.subset subset_closure) hg) ξ:=by
  let hb:=D.compact.isBounded.subset subset_closure
  unfold Construction.canonicalInteractionEnergy interactionEnergy
  apply DifferentiableAt.fun_sum
  intro i _
  unfold configurationPhi
  apply DifferentiableAt.sub
  · have hh:ContDiffAt ℝ 1 (fun β:Fin N→E=>canonicalRobin D.isOpen hb hg (β i)) ξ:=
      ((canonicalRobin_contDiffOn_one D.isOpen hb hg _ (hξ.1 i)).contDiffAt (D.isOpen.mem_nhds (hξ.1 i))).comp
        (f:=fun β:Fin N→E=>β i) ξ (contDiff_apply ℝ E i).contDiffAt
    exact hh.differentiableAt (by norm_num)
  · apply DifferentiableAt.fun_sum
    intro j hj
    have hn:=hξ.2 i j (Finset.mem_erase.mp hj).1.symm
    have hG:=canonicalGreen_contDiffAt D.isOpen hb hg (hξ.1 i) (hξ.1 j) hn
    have hh:ContDiffAt ℝ 2 (fun β:Fin N→E=>canonicalGreen D.isOpen hb hg (β i,β j)) ξ:=
      hG.comp (f:=fun β:Fin N→E=>(β i,β j)) ξ
        ((contDiff_apply ℝ E i).contDiffAt.prodMk (contDiff_apply ℝ E j).contDiffAt)
    exact hh.differentiableAt (by norm_num)

theorem polygon_canonical_energy {k:ℕ} [NeZero k] {r b s:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (hs:s∈Ioo r b):
    let D:=annulusDomain r b hr hrb
    Construction.canonicalInteractionEnergy D.isOpen (D.compact.isBounded.subset subset_closure) hg (@polygon k _ s)=
      k*polygonPotential (k:=k) D hg s:=by
  intro D
  rw [←polygon_energy_eq hr hrb hg hs]
  unfold Construction.canonicalInteractionEnergy interactionEnergy configurationPhi
  apply Finset.sum_congr rfl
  intro i _
  rw [canonicalRobin_eq_actual D hg (polygon_mem hr hs i)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact canonicalGreen_eq_actual D hg (polygon_mem hr hs j) (polygon s i)

/-- The directional derivative of the actual interaction energy along
the polygon includes all moving vertices and all ordered pairs. -/
theorem polygon_gradient_pairing {k:ℕ} [NeZero k] {r b s:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (hs:s∈Ioo r b):
    let D:=annulusDomain r b hr hrb
    let G:=Construction.canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg
    (∑i,inner ℝ (G (@polygon k _ s) i) (polygonDirection i))=
      k*deriv (polygonPotential (k:=k) D hg) s:=by
  intro D G
  let Φ:=Construction.canonicalInteractionEnergy (N:=k) D.isOpen (D.compact.isBounded.subset subset_closure) hg
  have hx:polygon s∈admissibleConfigurations k D.region:=⟨polygon_mem hr hs,
    fun _ _ hij=>(polygon_injective (hr.trans hs.1)).ne hij⟩
  have hd:DifferentiableAt ℝ Φ (polygon s):=canonical_energy_differentiable D hg hx
  have hp:HasDerivAt (@polygon k _) (@polygonDirection k _) s:=by
    convert! (hasDerivAt_id s).smul_const (@polygonDirection k _) using 1
    simp only [one_smul]
  have he:(Φ∘polygon)=ᶠ[𝓝 s](fun t=>(k:ℝ)*polygonPotential (k:=k) D hg t):=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (fun _ ht=>polygon_canonical_energy hr hrb hg ht)
  have hchain:=(hd.hasFDerivAt.comp_hasDerivAt s hp).deriv
  rw [show (∑i,inner ℝ (G (polygon s) i) (polygonDirection i))=fderiv ℝ Φ (polygon s) polygonDirection from
    partial_gradient_sum hd _,←hchain,he.deriv_eq]
  exact ((polygonPotential_differentiable (k:=k) hr hrb hg hs).hasDerivAt.const_mul (k:ℝ)).deriv

end PlanarArxiv.AnnularGreen
