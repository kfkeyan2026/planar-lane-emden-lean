import PaperMorseActualSpectralBlowup
import PaperMorseCommonSpectralBlowup
import PaperMorseScalarBarrierIdentity
import PaperMorseLiouvilleSpectrum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction BoundaryGeometry.HolderGeometry
open RadialPower
open RadialPower.Matching RadialPower.ReducedEquations RadialPower.ProjectedLinear
open RadialPower.LinearBarrier RadialPower.ProjectionCell RadialPower.Geometric
local notation "E" => PlanarPDE.Plane

/-- Actual unstable energy eigenvectors of the same scalar construction
have a common finite-core limit with at least one nonzero component. The
limit spectral parameter is proved to be zero or one; no global scaled
potential bound, presumed core capture, or spherical spectrum is assumed. -/
theorem actual_selected_common_spectral_limit (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P l r σ:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    (hη:0<η) (hM:0<M) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (hin:SelectedInnerScale A Ξ)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region) ∧
      EqOn (Z n).v ((A (p n) (hp n)).correctedV (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    (s:ℕ→Energy D.isOpen) (mu:ℕ→ℝ) (hmu:∀n,1 < mu n)
    (he:∀n,weightU D (Z n) (hp2 n) (s n)=mu n • s n) (hs:∀n,s n≠0) :
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let ξ:=fun n=>(Ξ (p n) (hp n) κ:Fin N→E)
    let δ:=fun n i=>Real.exp (-(p n*concentrationRate κ+
      (((A (p n) (hp n)).d (κ,Ξ (p n) (hp n) κ)).z i).1))
    ∃v:ℕ→E→ℝ,
      (∀n,∃B:ℝ,0<B ∧v n=ᵐ[volume.restrict D.region](fun x=>B⁻¹*j (s n) x)) ∧
      (∀n,(∀x∈closure D.region,|v n x|≤1) ∧∃x∈D.region,|v n x|=1) ∧
      ∃lam∈Icc (0:ℝ) 1,∃φ:ℕ→ℕ,StrictMono φ ∧∃U:Fin N→E→ℝ,
        Tendsto (fun n=>(mu (φ n))⁻¹) atTop (𝓝 lam) ∧
        (lam=0 ∨lam=1) ∧(∃i:Fin N,U i≠fun _=>0) ∧
        ∀i,ContDiff ℝ 2 (U i) ∧(∀y,|U i y|≤1) ∧
          (∀y,-Laplacian.laplacian (U i) y=lam*(Real.exp (RadialShooting.equalProfile ‖y‖)*U i y)) ∧
          ∀R:ℝ,TendstoUniformlyOn (fun n y=>v (φ n) (ξ (φ n) i+δ (φ n) i•y)) (U i) atTop (closedBall 0 R) ∧
            TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>v (φ n) (ξ (φ n) i+δ (φ n) i•y)))
              (fderiv ℝ (U i)) atTop (closedBall 0 R) := by
  intro j ξ δ
  choose B hB v hv hv1 hv2 hv0 hvw hve hvb hvm using
    (fun n=>scalar_eigenfunction_sup_normalization D hg (hp2 n) (Z n) (s n)
      (ne_of_gt (zero_lt_one.trans (hmu n))) (he n) (hs n))
  have hmi:∀n,(mu n)⁻¹∈Icc (0:ℝ) 1:=fun n=>
    ⟨inv_nonneg.mpr (zero_lt_one.trans (hmu n)).le,inv_le_one_of_one_le₀ (hmu n).le⟩
  obtain ⟨lam,hlam,τ,hτ,hmt⟩:=isCompact_Icc.tendsto_subseq hmi
  have hδt:∀i,Tendsto (fun n=>δ n i) atTop (𝓝 0):=fun i=>
    (hin.path_scales hp hpt (fun _=>κ)
      (by simpa only [hκ] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1)))
      zero_lt_one i).1
  have hball:∀n i,ball (ξ n i) ρ⊆D.region:=fun n i=>
    (ball_subset_ball (by linarith : ρ≤4*ρ)).trans (hinside _ (Ξ (p n) (hp n) κ).property i)
  let a:=fun n x=>p n*((Z n).u x)^(p n-1)
  have ha:∀n,ContinuousOn (a n) D.region:=fun n=>
    (((Z n).continuous_u.mono subset_closure).rpow_const
      (fun _ _=>Or.inr (by linarith [hp2 n]))).const_mul (p n)
  have hc:∀i R,TendstoUniformlyOn (fun n y=>(δ n i)^2*a n (ξ n i+δ n i•y))
      (fun y=>Real.exp (RadialShooting.equalProfile ‖y‖)) atTop (closedBall 0 R):=by
    intro i R
    have ht:=hin.scalar_coefficient_uniform hp hpt κ hκ i (fun n=>(Z n).u)
      (fun n x hx=>(Z n).positive_u x hx |>.le) (fun n=>(hZ n).1.mono subset_closure) R
    convert! ht using 1
    ext n y
    dsimp only [a,δ,ξ]
    ring
  obtain ⟨φ,hφ,U,hU⟩:=scalar_common_spectral_blowup hρ
    (fun n=>v (τ n)) (fun n=>a (τ n)) (fun n=>ξ (τ n)) (fun n=>δ (τ n))
    (fun n=>(mu (τ n))⁻¹) (fun _ _=>Real.exp_pos _) (fun i=>(hδt i).comp hτ.tendsto_atTop)
    (fun n=>hmi (τ n)) hmt (fun n=>hball (τ n)) (fun n=>hv2 (τ n)) (fun n=>ha (τ n))
    (fun n=>hve (τ n)) (fun n x hx=>hvb (τ n) x (subset_closure hx)) scalar_bubble_potential_smooth
    (fun i R=>(hc i R).seq_tendstoUniformlyOn τ hτ.tendsto_atTop)
  obtain ⟨w,R,T,c,Q,hR,hT,hc0,_hQ,hw,hbar⟩:=uniform_actual_sharp_spectral_barrier
    D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hσ hm hρ hH hCg hCg hη hM hK hinside
  let b:ℝ:=1/(4*(1+T))
  have hb0:0<b:=by dsimp only [b]; positivity
  have hcap:∀ᶠn in atTop,∃i:Fin N,∃x∈closedBall (ξ n i) (R*δ n i),b≤|v n x|:=by
    filter_upwards [hpt.eventually (eventually_ge_atTop Q)] with n hn
    let t:Icc k₀ k₁ × K:=(κ,Ξ (p n) (hp n) κ)
    let d:ActualLinearBackground D.isOpen hb hg k₀ k₁ ρ H Cg Cg m K:=(A (p n) (hp n)).d t
    have hdp:d.p=p n:=(A (p n) (hp n)).hdp t
    have hdk:d.κ=(κ:ℝ):=(A (p n) (hp n)).hdk t
    have hdx:d.ξ=ξ n:=(A (p n) (hp n)).hdx t
    have hpot:=sharp_potentials_of_scalar_solution D hb hg d ((A (p n) (hp n)).z t)
      (hdk.trans hκ) hdp (Z n) (hZ n).1 (hZ n).2
    have hbn:=hbar d (hdp.symm ▸ hn) ((A (p n) (hp n)).z t)
      ((A (p n) (hp n)).small t) ((mu n)⁻¹) (hmi n).2
    have hbar':∀x∈exteriorDomain D.region R (δ n) (ξ n),
        ContDiffAt ℝ 2 (barrier w σ R (δ n) (ξ n)) x ∧
        1≤barrier w σ R (δ n) (ξ n) x ∧barrier w σ R (δ n) (ξ n) x≤T ∧
        c*RadialPower.Residual.residualWeight σ (δ n) (ξ n) x≤
          -Laplacian.laplacian (barrier w σ R (δ n) (ξ n)) x-
          ((mu n)⁻¹*a n x+(mu n)⁻¹*a n x)*barrier w σ R (δ n) (ξ n) x:=by
      intro x hx
      have hh:=hbn x (by simpa only [hdp,hdk,hdx] using hx)
      rw [(hpot x hx.1).1,(hpot x hx.1).2] at hh
      simpa only [hdp,hdk,hdx] using hh
    obtain ⟨i,x,_hx,hxc,hxb⟩:=MorseSphere.scalar_spectral_core_capture D.isOpen hb
      (hv1 n).continuousOn (fun x hx=>(hv2 n x hx).contDiffAt (D.isOpen.mem_nhds hx))
      (fun x hx=>hv0 n hx) (fun x hx=>mul_nonneg (by linarith [hp2 n])
        (Real.rpow_nonneg ((Z n).positive_u x hx).le _))
      (hmi n).1 (fun x hx=>by simpa only [mul_assoc] using hve n x hx)
      hw.continuousOn (zero_lt_one.trans_le hR) hT.le hc0 (fun _=>Real.exp_pos _) (ξ n) hbar' (hvm n)
    exact ⟨i,x,hxc,hxb⟩
  have hnonzero:∃i:Fin N,U i≠fun _=>0:=common_core_limit_nonzero
    (fun n=>v ((τ ∘ φ) n)) (fun n=>ξ ((τ ∘ φ) n)) (fun n=>δ ((τ ∘ φ) n))
    (fun _ _=>Real.exp_pos _) U hb0 ((hτ.comp hφ).tendsto_atTop.eventually hcap)
    (fun i=>(hU i).2.2.2 R |>.1)
  obtain ⟨i,hi⟩:=hnonzero
  have hparam:lam=0 ∨lam=1:=MorseSphere.bounded_liouville_parameter_zero_or_one
    (hU i).1 (hU i).2.1 (fun x=>by simpa only [mul_assoc] using (hU i).2.2.1 x)
    hlam.1 hlam.2 hi
  exact ⟨v,fun n=>⟨B n,hB n,hv n⟩,fun n=>⟨hvb n,hvm n⟩,
    lam,hlam,τ ∘ φ,hτ.comp hφ,U,hmt.comp hφ.tendsto_atTop,hparam,⟨i,hi⟩,hU⟩

end PlanarArxiv.GroundStateEnergy
