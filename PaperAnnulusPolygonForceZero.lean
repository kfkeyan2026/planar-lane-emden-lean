import PaperAnnulusEquivariantFamily
import PaperAnnulusHolderDomain
import PaperAnnulusPolygonScalar
import PaperUniqueReducedZeroCanonicalC1
import UniqueReducedZeroC1Stability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators RealInnerProductSpace
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

theorem polygon_scalar_force {k:ℕ} [NeZero k] {r b s k₀ k₁:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) {K:Set (Fin k→E)}
    (F:EquivariantFamily (annulusDomain r b hr hrb) hg k₀ k₁ K)
    {p:ℝ} (hp:F.P≤p) (κ:Icc k₀ k₁) (hs:s∈Ioo r b) (hx:polygon s∈F.neighborhood):
    let D:=annulusDomain r b hr hrb
    let A:=F.A p hp
    let g:=(A.ambientForce κ (polygon s) 0) 0
    (∀i,A.ambientForce κ (polygon s) i=g • polygonDirection i) ∧
      |g-deriv (polygonPotential (k:=k) D hg) s|≤F.C*Real.log p/p:=by
  intro D A g
  let x:F.neighborhood:=⟨polygon s,hx⟩
  have hv:∀i,A.ambientForce κ (polygon s) i=g • polygonDirection i:=by
    apply polygon_vectors_radial s
    intro e τ hτ
    apply (F.equivariant p hp κ x x e τ ?_ hτ).2.2
    intro y
    change (r<‖y‖ ∧ ‖y‖<b) ↔ r<‖e y‖ ∧ ‖e y‖<b
    rw [e.norm_map]
  refine ⟨hv,polygon_scalar_error _ _ hv (polygon_gradient_pairing hr hrb hg hs) ?_⟩
  have hh:=annulus_holder_geometry hr hrb (α:=(1/2:ℝ≥0)) (by norm_num)
  have herror:=RadialPower.ReducedC1.configurationC1Error_pointwise F.compact
    (fun _ hy=>A.ambientForce_contDiffAt κ hy)
    (fun _ hy=>Construction.canonical_configuration_gradient_contDiffAt D.isOpen
      (D.compact.isBounded.subset subset_closure) hg hh (by norm_num) (by norm_num) (F.admissible hy)) hx
  exact herror.1.trans (A.ambientForce_configurationC1Error κ)

theorem polygon_force_zero_on_bracket {k:ℕ} [NeZero k] {r b u v k₀ k₁:ℝ}
    (hr:0<r) (hrb:r<b) (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    (hru:r<u) (huv:u<v) (hvb:v<b)
    (F:EquivariantFamily (annulusDomain r b hr hrb) hg k₀ k₁ ((@polygon k _) '' Icc u v))
    (hu:deriv (polygonPotential (k:=k) (annulusDomain r b hr hrb) hg) u<0)
    (hv:0<deriv (polygonPotential (k:=k) (annulusDomain r b hr hrb) hg) v):
    ∃T:ℝ,F.P≤T ∧ ∀p (hp:F.P≤p),T≤p→∀κ:Icc k₀ k₁,∃s∈Icc u v,
      (F.A p hp).ambientForce κ (polygon s)=0:=by
  let f:=polygonPotential (k:=k) (annulusDomain r b hr hrb) hg
  have hmargin:0 < min (-deriv f u) (deriv f v):=lt_min (neg_pos.mpr hu) hv
  have hlim:Tendsto (fun p:ℝ=>F.C*Real.log p/p) atTop (𝓝 0):=by
    have hh:=(Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul F.C
    simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using hh
  obtain ⟨Q,hQ⟩:=eventually_atTop.mp (hlim.eventually (gt_mem_nhds hmargin))
  refine ⟨max F.P Q,le_max_left _ _,?_⟩
  intro p hp hpT κ
  let A:=F.A p hp
  let g (s:ℝ):=(A.ambientForce κ (polygon s) 0) 0
  have hx (s:ℝ) (hs:s∈Icc u v):polygon s∈F.neighborhood:=
    interior_subset (F.inside (mem_image_of_mem _ hs))
  have happrox (s:ℝ) (hs:s∈Icc u v):|g s-deriv f s|≤F.C*Real.log p/p:=
    (polygon_scalar_force hr hrb hg F hp κ ⟨hru.trans_le hs.1,hs.2.trans_lt hvb⟩ (hx s hs)).2
  have hsmall:=hQ p ((le_max_right _ _).trans hpT)
  have hu':g u≤0:=by
    have e:=((le_abs_self _).trans (happrox u (left_mem_Icc.mpr huv.le))).trans_lt (hsmall.trans_le (min_le_left _ _))
    linarith
  have hv':0≤g v:=by
    have e:=((neg_le_abs _).trans (happrox v (right_mem_Icc.mpr huv.le))).trans_lt (hsmall.trans_le (min_le_right _ _))
    linarith
  have hc:ContinuousOn g (Icc u v):=by
    intro s hs
    exact (((PiLp.continuous_apply 2 (fun _:Fin 2=>ℝ) 0).continuousAt.comp
      ((continuous_apply (0:Fin k)).continuousAt.comp
        ((A.ambientForce_contDiffAt κ (hx s hs)).continuousAt.comp continuous_polygon.continuousAt)))).continuousWithinAt
  obtain ⟨s,hs,hz⟩:=intermediate_value_Icc huv.le hc ⟨hu',hv'⟩
  refine ⟨s,hs,?_⟩
  have hrad:=(polygon_scalar_force hr hrb hg F hp κ ⟨hru.trans_le hs.1,hs.2.trans_lt hvb⟩ (hx s hs)).1
  change g s=0 at hz
  funext i
  have he:A.ambientForce κ (polygon s) i=g s • polygonDirection i:=hrad i
  change A.ambientForce κ (polygon s) i=(0:E)
  rw [he,hz,zero_smul]

end PlanarArxiv.AnnularGreen
