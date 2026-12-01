import PaperGroundStateDirectionContraction
import PaperGroundStateTwoFactors

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectionWeak GroundStateIndex

/-- The positive source direction is an actual expanding direction,
obtained from the two original nonlinear Poisson equations. -/
theorem actual_expanding_direction (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q:ℝ} (hp:2≤p) (hq:2≤q) (Z:Solution D p q):
    ‖stateV D Z hp‖<‖birmanSchwinger D Z hp hq (stateV D Z hp)‖:=by
  let μ:=volume.restrict D.region
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hsrc:MemLp (fun x=>(Z.v x)^p) 2 μ:=
    (ClassicalH01.solution_sources_memLp D hp0 hq0 Z 2).1
  let f:=hsrc.toLp (fun x=>(Z.v x)^p)
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let u:=j (j.adjoint f)
  have hZ: IsH01Poisson D.region f Z.u:=by
    have hz:=(ClassicalH01.solution_isH01Poisson D hp0 hq0 Z).1
    refine ⟨hz.1,?_⟩
    intro ww φ hφ wφ
    obtain ⟨hi,he⟩:=hz.2 ww φ hφ wφ
    have ha:(fun x=>(Z.v x)^p*φ x)=ᵐ[μ]fun x=>f x*φ x:=
      hsrc.coeFn_toLp.mono fun x hx=>by dsimp only; rw[hx]
    exact ⟨hi.congr ha,he.trans (integral_congr_ae ha)⟩
  have hu:u=ᵐ[μ]Z.u:=
    (poisson_eq_valueMap_adjoint D.isOpen (D.compact.isBounded.subset subset_closure) f hZ).symm
  have hroot:rootV D Z hp (stateV D Z hp)=Real.sqrt p • f:=by
    apply Lp.ext
    filter_upwards [mulL2_ae μ (fun x=>rootPower p (Z.v x))
      (rootPower_memLp D Z.continuous_v (by linarith :1≤p) ∞) (stateV D Z hp),
      stateV_ae D Z hp,hsrc.coeFn_toLp,Lp.coeFn_smul (Real.sqrt p) f,
      ae_restrict_mem D.isOpen.measurableSet] with x hm hs hf hsm hx
    change (rootV D Z hp) (stateV D Z hp) x = rootPower p (Z.v x) * stateV D Z hp x at hm
    change f x = (Z.v x)^p at hf
    rw[hm,hs,hsm,Pi.smul_apply,smul_eq_mul,hf]
    exact rootPower_mul_statePower (Z.positive_v x hx)
  have hrootU:rootU D Z hq u=Real.sqrt q • stateU D Z hq:=by
    apply Lp.ext
    filter_upwards [mulL2_ae μ (fun x=>rootPower q (Z.u x))
      (rootPower_memLp D Z.continuous_u (by linarith :1≤q) ∞) u,
      hu,stateU_ae D Z hq,Lp.coeFn_smul (Real.sqrt q) (stateU D Z hq),
      ae_restrict_mem D.isOpen.measurableSet] with x hm hu hs hsm hx
    change (rootU D Z hq) u x = rootPower q (Z.u x) * u x at hm
    rw[hm,hu,hsm,Pi.smul_apply,smul_eq_mul,hs]
    exact rootPower_mul_self (Z.positive_u x hx)
  have hB:birmanSchwinger D Z hp hq (stateV D Z hp)=
      (Real.sqrt p*Real.sqrt q) • stateU D Z hq:=by
    rw[birmanSchwinger_apply,hroot,map_smul,map_smul,map_smul]
    change Real.sqrt p • rootU D Z hq u=_
    rw[hrootU,smul_smul]
  have hnorm:‖birmanSchwinger D Z hp hq (stateV D Z hp)‖^2=p*q*solutionEnergy Z:=by
    rw[hB,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity :0≤Real.sqrt p*Real.sqrt q),
      mul_pow,Real.sq_sqrt hp0.le,Real.sq_sqrt hq0.le,(states_norm_sq D Z hp hq).2]
  have hE:0<solutionEnergy Z:=(GreenOperator.positive_solution_quotient D hg hp hq Z).1
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw[hnorm,(states_norm_sq D Z hp hq).1]
  have hpq:1<p*q:=by nlinarith
  nlinarith

/-- Part (i), negative-dimension assertion, for the original least-energy
solution and the actual two-weight Dirichlet Schur form. -/
theorem least_energy_schur_index_one (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℝ} (hp:2≤p) (hq:2≤q)
    (Z:Solution D p q) (hZ:IsLeastEnergy Z):
    IsGreatest (PaperRelativeIndex.negativeDimensions (fun h:Energy D.isOpen=>inner ℝ
      (ProjectedSchur.schur
        ((1/2:ℝ) • ((factorU D Z hq).adjoint.comp (factorU D Z hq)+
          (factorV D Z hp).adjoint.comp (factorV D Z hp)))
        ((1/2:ℝ) • ((factorU D Z hq).adjoint.comp (factorU D Z hq)-
          (factorV D Z hp).adjoint.comp (factorV D Z hp))) h) h)) 1:=by
  rw[two_factor_schur_negativeDimensions]
  exact contraction_hyperplane_negative_index_one (birmanSchwinger D Z hp hq) (stateV D Z hp)
    (actual_expanding_direction D hg hp hq Z)
    (actual_hyperplane_contraction D hg hconn hp hq Z hZ)

end PlanarArxiv.GroundStateEnergy
