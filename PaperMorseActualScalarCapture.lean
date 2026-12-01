import PaperMorseScalarBarrierIdentity
import PaperCoreLogBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.LinearBarrier RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

/-- One threshold and one capture constant work for every actual scalar
eigenfunction and every spectral parameter in [0,1] on the same background. -/
theorem uniform_actual_scalar_core_capture (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1)
    {N:ℕ} {k₀ k₁ m l r ρ H Cg Cr σ η M:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hM:0<M) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region) :
    ∃R b P:ℝ,1≤R ∧0<b ∧0<P ∧
      ∀d:ActualLinearBackground D.isOpen hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→d.κ=1→
      ∀z:(closure D.region →ᵇ ℝ)×(closure D.region →ᵇ ℝ),
      ‖z‖≤M*(Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ)))^η→
      ∀Z:Solution D d.p d.p,
      EqOn Z.u (fun x=>d.sumU x+closedDatumExtension z.1 x) (closure D.region)→
      EqOn Z.v (fun x=>d.sumV x+closedDatumExtension z.2 x) (closure D.region)→
      ∀(u:E→ℝ)(lam:ℝ),lam∈Icc (0:ℝ) 1→
      ContDiffOn ℝ 1 u (closure D.region)→ ContDiffOn ℝ 2 u D.region→
      EqOn u 0 (frontier D.region)→
      (∀x∈D.region,-Laplacian.laplacian u x=lam*(d.p*(Z.u x)^(d.p-1)*u x))→
      (∃x∈D.region,|u x|=1)→
      ∃i:Fin N,∃x∈closedBall (d.ξ i) (R*d.cellScale i),b≤|u x| := by
  obtain ⟨w,R,T,c,P,hR,hT,hc,hP,hw,hbar⟩:=uniform_actual_sharp_spectral_barrier
    D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hσ hm hρ hH hCg hCr hη hM hK hinside
  refine ⟨R,1/(4*(1+T)),P,hR,by positivity,hP,?_⟩
  intro d hd hκ z hz Z hZu hZv u lam hlam hu1 hu2 hu0 hPDE hpeak
  have hpot:=sharp_potentials_of_scalar_solution D hb hg d z hκ rfl Z hZu hZv
  have hbr:∀x∈exteriorDomain D.region R d.cellScale d.ξ,
      ContDiffAt ℝ 2 (barrier w σ R d.cellScale d.ξ) x ∧
      1≤barrier w σ R d.cellScale d.ξ x ∧barrier w σ R d.cellScale d.ξ x≤T ∧
      c*Residual.residualWeight σ d.cellScale d.ξ x≤
        -Laplacian.laplacian (barrier w σ R d.cellScale d.ξ) x-
          (lam*(d.p*(Z.u x)^(d.p-1))+lam*(d.p*(Z.u x)^(d.p-1)))*
            barrier w σ R d.cellScale d.ξ x:=by
    intro x hx
    have hh:=hbar d hd z hz lam hlam.2 x hx
    rw [(hpot x hx.1).1,(hpot x hx.1).2] at hh
    exact hh
  obtain ⟨i,x,_hx,hxc,hxb⟩:=MorseSphere.scalar_spectral_core_capture D.isOpen hb
    hu1.continuousOn (fun x hx=>(hu2 x hx).contDiffAt (D.isOpen.mem_nhds hx))
    (fun x hx=>hu0 hx) (fun x hx=>mul_nonneg (by linarith [d.hp])
      (Real.rpow_nonneg (Z.positive_u x hx).le _))
    hlam.1 (fun x hx=>by simpa only [mul_assoc] using hPDE x hx)
    hw.continuousOn (zero_lt_one.trans_le hR) hT.le hc d.cellScale_pos d.ξ hbr hpeak
  exact ⟨i,x,hxc,hxb⟩

end PlanarArxiv.GroundStateEnergy
