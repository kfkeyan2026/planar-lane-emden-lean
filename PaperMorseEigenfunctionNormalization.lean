import PaperMorseScalarEigenfunction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear Construction
local notation "E" => PlanarPDE.Plane

/-- Actual scalar spectral vectors admit the usual supremum normalization,
with a maximum attained in the physical interior and their original weighted
equation unchanged. This is the normalization used in blow-up analysis. -/
theorem scalar_eigenfunction_sup_normalization (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p:ℝ} (hp:2≤p) (Z:Solution D p p) (s:Energy D.isOpen)
    {μ:ℝ} (hμ:μ≠0) (he:weightU D Z hp s=μ • s) (hs:s≠0):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    ∃M:ℝ,0<M ∧∃φ:E→ℝ,
      φ=ᵐ[volume.restrict D.region](fun x=>M⁻¹*j s x) ∧
      ContDiffOn ℝ 1 φ (closure D.region) ∧ContDiffOn ℝ 2 φ D.region ∧
      EqOn φ 0 (frontier D.region) ∧
      IsH01Poisson D.region (fun x=>μ⁻¹*(p*(Z.u x)^(p-1)*φ x)) φ ∧
      (∀x∈D.region,-Laplacian.laplacian φ x=μ⁻¹*(p*(Z.u x)^(p-1)*φ x)) ∧
      (∀x∈closure D.region,|φ x|≤1) ∧∃x∈D.region,|φ x|=1:=by
  obtain ⟨ψ,hψ,hψ1,_,hψ0,hψw,_,hne⟩:=scalar_weight_eigenvector_classical D hg hp Z s hμ he hs
  have hex:∃y∈D.region,ψ y≠0:=by
    by_contra h
    push Not at h
    exact hne h
  obtain ⟨y,hy,hy0⟩:=hex
  obtain ⟨x,hxc,hmax⟩:=D.compact.exists_isMaxOn (D.nonempty.mono subset_closure) hψ1.continuousOn.abs
  let M:=|ψ x|
  have hM:0<M:=(abs_pos.mpr hy0).trans_le (hmax (subset_closure hy))
  have hx:x∈D.region:=by
    by_contra hx
    have hxf:x∈frontier D.region:=by
      rw[D.isOpen.frontier_eq]
      exact ⟨hxc,hx⟩
    have hz:ψ x=0:=hψ0 hxf
    exact hM.ne' (by simp only[M,hz,abs_zero])
  let φ:=fun z=>M⁻¹*ψ z
  have hφ1:ContDiffOn ℝ 1 φ (closure D.region):=contDiffOn_const.mul hψ1
  have hφw:IsH01Poisson D.region (fun z=>μ⁻¹*(p*(Z.u z)^(p-1)*φ z)) φ:=by
    convert! isH01Poisson_smul D.isOpen hψw M⁻¹ using 1
    ext z
    dsimp only[φ]
    ring
  have hu1:ContDiffOn ℝ 1 Z.u D.region:=fun z hz=>
    ((Z.smooth_u z hz).of_le (by norm_num)).contDiffWithinAt
  have hsource:ContDiffOn ℝ 1 (fun z=>μ⁻¹*(p*(Z.u z)^(p-1)*φ z)) D.region:=
    contDiffOn_const.mul ((contDiffOn_const.mul
      (hu1.rpow_const_of_ne (fun z hz=>(Z.positive_u z hz).ne'))).mul (hφ1.mono subset_closure))
  obtain ⟨hφ2,hφeq⟩:=isH01Poisson_C1_interior_classical D.isOpen
    (D.compact.isBounded.subset subset_closure) hφw (hφ1.mono subset_closure) hsource
  refine ⟨M,hM,φ,?_,hφ1,hφ2,?_,hφw,hφeq,?_,x,hx,?_⟩
  · exact hψ.mono fun z hz=>congrArg (M⁻¹*·) hz
  · intro z hz
    simp only[φ,hψ0 hz,mul_zero,Pi.zero_apply]
  · intro z hz
    change |M⁻¹*ψ z|≤1
    rw[abs_mul,abs_of_pos (inv_pos.mpr hM)]
    calc
      M⁻¹*|ψ z|≤M⁻¹*M:=mul_le_mul_of_nonneg_left (hmax hz) (inv_nonneg.mpr hM.le)
      _=1:=inv_mul_cancel₀ hM.ne'
  · change |M⁻¹*ψ x|=1
    rw[abs_mul,abs_of_pos (inv_pos.mpr hM)]
    exact inv_mul_cancel₀ hM.ne'

end PlanarArxiv.GroundStateEnergy
