import PaperMorseScalarEigenfunction
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE
local notation "E" => PlanarPDE.Plane

/-- Energy orthogonality is preserved by arbitrary nonzero supremum
normalizations in the genuine physical weighted integral. -/
theorem scalar_eigenvectors_weighted_orthogonal (D:Domain) {p:ℝ} (hp:2≤p)
    (Z:Solution D p p) (s t:Energy D.isOpen) {mu a b:ℝ}
    (he:weightU D Z hp s=mu • s) (hst:inner ℝ s t=0)
    {u v:E→ℝ}
    (hu:u=ᵐ[volume.restrict D.region](fun x=>a*valueMap (by norm_num) D.isOpen
      (D.compact.isBounded.subset subset_closure) s x))
    (hv:v=ᵐ[volume.restrict D.region](fun x=>b*valueMap (by norm_num) D.isOpen
      (D.compact.isBounded.subset subset_closure) t x)) :
    (∫x in D.region,p*(Z.u x)^(p-1)*(u x*v x))=0 := by
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  have hh:=(energy_poisson_pairing D (weightU D Z hp s) t _ (weightU_poisson D Z hp s)).2
  rw [he,inner_smul_left,hst,mul_zero] at hh
  calc
    _ = (a*b)*(∫x in D.region,(p*(Z.u x)^(p-1)*j s x)*j t x):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hu,hv] with x hux hvx
      rw [hux,hvx]
      dsimp only [j]
      ring
    _ = 0 := by rw [←hh,mul_zero]

/-- Nonzero orthogonal core coefficient vectors cannot outnumber the actual
physical cores. This finite-dimensional step makes no spectral assumptions. -/
theorem orthogonal_core_vectors_card_le {d N:ℕ}
    (c:Fin d→EuclideanSpace ℝ (Fin N))
    (hc:∀i,c i≠0) (horth:∀i j,i≠j→inner ℝ (c i) (c j)=0) : d≤N := by
  have hli:LinearIndependent ℝ c:=linearIndependent_of_ne_zero_of_inner_eq_zero hc horth
  simpa only [Fintype.card_fin,finrank_euclideanSpace] using
    hli.fintype_card_le_finrank

end PlanarArxiv.GroundStateEnergy
