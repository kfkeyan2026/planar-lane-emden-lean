import PaperMorseDisjointCutoffs
import PaperGroundStateClassicalKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear Construction
local notation "E" => PlanarPDE.Plane

/-- A genuine eigenvector of the compact weighted energy operator solves
the actual scalar weighted Dirichlet equation, with reciprocal eigenvalue. -/
theorem scalar_weight_eigenvector_weak (D:Domain) {p:ℝ} (hp:2≤p)
    (Z:Solution D p p) (s:Energy D.isOpen) {μ:ℝ} (hμ:μ≠0)
    (he:weightU D Z hp s=μ • s):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    IsH01Poisson D.region (fun x=>μ⁻¹*(p*(Z.u x)^(p-1)*j s x)) (j s):=by
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  have h:=isH01Poisson_smul D.isOpen (weightU_poisson D Z hp s) μ⁻¹
  apply h.congr_ae
  have hj:j (weightU D Z hp s)=μ • j s:=by rw[he,map_smul]
  change (fun x=>μ⁻¹*j (weightU D Z hp s) x)=ᵐ[volume.restrict D.region]j s
  rw[hj]
  filter_upwards [Lp.coeFn_smul μ (j s)] with x hx
  rw[hx]
  simp only[Pi.smul_apply,smul_eq_mul]
  field_simp

/-- No classical regularity is postulated for spectral vectors: the true
L2 Green representative and the original C2 boundary supply it. -/
theorem scalar_weight_eigenvector_classical (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p:ℝ} (hp:2≤p) (Z:Solution D p p) (s:Energy D.isOpen)
    {μ:ℝ} (hμ:μ≠0) (he:weightU D Z hp s=μ • s) (hs:s≠0):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    ∃φ:E→ℝ,φ=ᵐ[volume.restrict D.region]j s ∧
      ContDiffOn ℝ 1 φ (closure D.region) ∧ContDiffOn ℝ 2 φ D.region ∧
      EqOn φ 0 (frontier D.region) ∧
      IsH01Poisson D.region (fun x=>μ⁻¹*(p*(Z.u x)^(p-1)*φ x)) φ ∧
      (∀x∈D.region,-Laplacian.laplacian φ x=μ⁻¹*(p*(Z.u x)^(p-1)*φ x)) ∧
      ¬EqOn φ 0 D.region:=by
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let a:=fun x=>μ⁻¹*(p*(Z.u x)^(p-1))
  have ha:ContinuousOn a (closure D.region):=
    ((Z.continuous_u.rpow_const (fun _ _=>Or.inr (by linarith))).const_mul p).const_mul μ⁻¹
  have hw:IsH01Poisson D.region (fun x=>a x*j s x) (j s):=by
    convert! scalar_weight_eigenvector_weak D hp Z s hμ he using 1
    ext x
    simp only[a]
    ring
  have hf:MemLp (fun x=>a x*j s x) 2 (volume.restrict D.region):=
    (Lp.memLp (j s)).mul' (ClassicalH01.continuous_closed_memLp D ha ∞)
  have hb:=D.compact.isBounded.subset subset_closure
  obtain ⟨φ,hφ,hφc,hφw⟩:=L2_weak_continuous_representative D.isOpen hb hg hf hw
  have hφw':IsH01Poisson D.region (fun x=>a x*φ x) φ:=
    poisson_source_congr_ae hφw (hφ.symm.mono fun x hx=>congrArg (a x*·) hx)
  obtain ⟨hφ1,hφ0⟩:=continuous_forcing_weak_solution_C1 D.isOpen hb hg (ha.mul hφc) hφw' hφc
  have hu1:ContDiffOn ℝ 1 Z.u D.region:=fun x hx=>
    ((Z.smooth_u x hx).of_le (by norm_num)).contDiffWithinAt
  have ha1:ContDiffOn ℝ 1 a D.region:=
    contDiffOn_const.mul (contDiffOn_const.mul
      (hu1.rpow_const_of_ne (fun x hx=>(Z.positive_u x hx).ne')))
  obtain ⟨hφ2,hφeq⟩:=isH01Poisson_C1_interior_classical D.isOpen hb hφw'
    (hφ1.mono subset_closure) (ha1.mul (hφ1.mono subset_closure))
  refine ⟨φ,hφ,hφ1,hφ2,hφ0,?_,?_,?_⟩
  · convert! hφw' using 1
    ext x
    simp only[a]
    ring
  · intro x hx
    simpa only[a,mul_assoc] using hφeq x hx
  · intro hz
    apply hs
    apply valueMap_zero_of_ae_zero D s
    exact hφ.symm.trans ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx=>hz hx)

/-- The sign of an actual scalar spectral direction is exactly the side
of the compact eigenvalue relative to one. -/
theorem scalar_weight_eigenvector_form (D:Domain) {p:ℝ} (hp:2≤p)
    (Z:Solution D p p) (s:Energy D.isOpen) {μ:ℝ}
    (he:weightU D Z hp s=μ • s):
    physicalQ D Z hp hp s=(1-μ)*‖s‖^2:=by
  rw[physicalQ_eq_schur,scalar_schur_operator D hp Z]
  change inner ℝ (s-weightU D Z hp s) s=_
  rw[he,inner_sub_left,inner_smul_left,real_inner_self_eq_norm_sq]
  simp only[conj_trivial]
  ring

end PlanarArxiv.GroundStateEnergy
