import PaperMorseFiniteDirections
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace BigOperators
namespace PlanarArxiv.GroundStateEnergy
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A family of exact testing identities determines the limit of the
rescaled spectral parameter from a single nonzero global mode. -/
theorem rescaled_eigenvalue_of_pairings (H:X→L[ℝ]X) (D:X≃L[ℝ]X)
    (α:X) (hα:α≠0) (hH:Function.Injective H)
    (r:ℕ→ℝ) (hr:∀ᶠn in atTop,r n≤0)
    (a b:X→ℕ→ℝ) {c:ℝ} (hc:0<c)
    (heq:∀v,∀ᶠn in atTop,r n*a v n=b v n)
    (ha:∀v,Tendsto (a v) atTop (𝓝 (inner ℝ α v)))
    (hb:∀v,Tendsto (b v) atTop (𝓝 (c*inner ℝ (H (D α)) (D v)))):
    ∃s:ℝ,s<0 ∧ Tendsto r atTop (𝓝 s) ∧
      ∀v,s*inner ℝ α v=c*inner ℝ (H (D α)) (D v):=by
  have hnon:inner ℝ α α≠0:=by rw [real_inner_self_eq_norm_sq];exact (sq_pos_of_pos (norm_pos_iff.mpr hα)).ne'
  let s:=c*inner ℝ (H (D α)) (D α)/inner ℝ α α
  have hrat:Tendsto r atTop (𝓝 s):=by
    apply ((hb α).div (ha α) hnon).congr'
    filter_upwards [heq α,(ha α).eventually_ne hnon] with n h hn
    exact (div_eq_iff hn).mpr h.symm
  have hS (v:X):s*inner ℝ α v=c*inner ℝ (H (D α)) (D v):=
    tendsto_nhds_unique ((hrat.mul (ha v)).congr' (heq v)) (hb v)
  have hs:s≤0:=le_of_tendsto_of_tendsto hrat tendsto_const_nhds hr
  refine ⟨s,lt_of_le_of_ne hs ?_,hrat,hS⟩
  intro hz
  have h:=hS (D.symm (H (D α)))
  rw [hz,zero_mul,D.apply_symm_apply] at h
  have hi:inner ℝ (H (D α)) (H (D α))=0:=(mul_eq_zero.mp h.symm).resolve_left hc.ne'
  have hv:H (D α)=0:=inner_self_eq_zero.mp hi
  exact hα (D.map_eq_zero_iff.mp (hH (hv.trans H.map_zero.symm)))

/-- Weighted physical translation vectors span an actual negative
subspace of the original configuration Hessian. Orthogonality is global. -/
theorem translation_dimension_le_negative_index (H:X→L[ℝ]X) (D:X≃L[ℝ]X)
    {d k:ℕ} (v:Fin d→X) (r:Fin d→ℝ) {c:ℝ} (hc:0<c)
    (hr:∀i,r i<0) (hn:∀i,v i≠0)
    (horth:∀i j,i≠j→inner ℝ (v i) (v j)=0)
    (hpair:∀i z,r i*inner ℝ (v i) z=c*inner ℝ (H (D (v i))) (D z))
    (hindex:IsGreatest (PaperRelativeIndex.negativeDimensions (fun x=>inner ℝ (H x) x)) k):
    d≤k:=by
  apply hindex.2
  apply MorseDirections.negative_dimension_of_orthogonal_family H (fun i=>D (v i))
  · intro i
    have hi:0 < inner ℝ (v i) (v i):=by
      rw [real_inner_self_eq_norm_sq];exact sq_pos_of_pos (norm_pos_iff.mpr (hn i))
    have h:=hpair i (v i)
    exact neg_of_mul_neg_right (h ▸ mul_neg_of_neg_of_pos (hr i) hi) hc.le
  · intro i j hij
    have h:=hpair i (v j)
    rw [horth i j hij,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc.ne'

end PlanarArxiv.GroundStateEnergy
