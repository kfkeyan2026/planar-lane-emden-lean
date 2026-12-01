import PaperMorseActualSpectralBlowup
import PaperMorseActualScalarCapture
import PaperMorseZeroFamilyBlowup
import PaperMorseConstantCoreCount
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

/-- An actual finite energy-orthogonal spectral family on the same scalar
construction whose inverse eigenvalues tend to zero has at most N members.
Normalization, all core limits, capture, and weighted Gram tightness are derived. -/
theorem actual_zero_parameter_family_card_le (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1)
    {N dM:ℕ} {k₀ k₁ ρ H Cg m η M Cc P l r σ:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    (hη:0<η) (hM:0<M) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))))
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (hin:SelectedInnerScale A Ξ)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region) ∧
      EqOn (Z n).v ((A (p n) (hp n)).correctedV (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    (s:Fin dM→ℕ→Energy D.isOpen) (mu:Fin dM→ℕ→ℝ)
    (hmu:∀j n,1 < mu j n)
    (he:∀j n,weightU D (Z n) (hp2 n) (s j n)=mu j n • s j n)
    (hs:∀j n,s j n≠0)
    (hst:∀n i j,i≠j→inner ℝ (s i n) (s j n)=0)
    (hmut:∀j,Tendsto (fun n=>(mu j n)⁻¹) atTop (𝓝 0)) : dM≤N := by
  let ξ:=fun n=>(Ξ (p n) (hp n) κ:Fin N→E)
  let δ:=fun n i=>Real.exp (-(p n*concentrationRate κ+
    (((A (p n) (hp n)).d (κ,Ξ (p n) (hp n) κ)).z i).1))
  choose B hB v hv hv1 hv2 hv0 hvw hve hvb hvm using
    (fun j n=>scalar_eigenfunction_sup_normalization D hg (hp2 n) (Z n) (s j n)
      (ne_of_gt (zero_lt_one.trans (hmu j n))) (he j n) (hs j n))
  have hmi:∀j n,(mu j n)⁻¹∈Icc (0:ℝ) 1:=fun j n=>
    ⟨inv_nonneg.mpr (zero_lt_one.trans (hmu j n)).le,inv_le_one_of_one_le₀ (hmu j n).le⟩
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
  obtain ⟨R,b,Q,hR,hb0,_hQ,hcapture⟩:=uniform_actual_scalar_core_capture D hb hg
    hholder hα hα1 hJ hk₀ hk hσ hm hρ hH hCg hCg hη hM hK hinside
  have hcap:∀j,∀ᶠn in atTop,∃i:Fin N,∃x∈closedBall (ξ n i) (R*δ n i),b≤|v j n x|:=by
    intro j
    filter_upwards [hpt.eventually_ge_atTop Q] with n hn
    let t:Icc k₀ k₁ × K:=(κ,Ξ (p n) (hp n) κ)
    let d:ActualLinearBackground D.isOpen hb hg k₀ k₁ ρ H Cg Cg m K:=(A (p n) (hp n)).d t
    have hdp:d.p=p n:=(A (p n) (hp n)).hdp t
    have hdk:d.κ=(κ:ℝ):=(A (p n) (hp n)).hdk t
    have hdx:d.ξ=ξ n:=(A (p n) (hp n)).hdx t
    have hh:=hcapture d (hdp.symm ▸ hn) (hdk.trans hκ) ((A (p n) (hp n)).z t)
      ((A (p n) (hp n)).small t)
    rw [hdp] at hh
    have hresult:=hh (Z n) (hZ n).1 (hZ n).2 (v j n) ((mu j n)⁻¹)
      (hmi j n) (hv1 j n) (hv2 j n) (hv0 j n) (hve j n) (hvm j n)
    simpa only [ActualLinearBackground.cellScale,hdp,hdk,hdx] using hresult
  obtain ⟨φ,hφ,c,hcn,hconv⟩:=finite_zero_parameter_core_limits hρ hb0 v a ξ δ
    (fun j n=>(mu j n)⁻¹) (fun _ _=>Real.exp_pos _) hδt hmi hmut hball hv2 ha hve
    (fun j n x hx=>hvb j n x (subset_closure hx)) scalar_bubble_potential_smooth hc hcap
  let d:ℕ→ActualLinearBackground D.isOpen hb hg k₀ k₁ ρ H Cg Cg m K:=
    fun n=>(A (p (φ n)) (hp (φ n))).d (κ,Ξ (p (φ n)) (hp (φ n)) κ)
  let z:ℕ→(closure D.region →ᵇ ℝ)×(closure D.region →ᵇ ℝ):=
    fun n=>(A (p (φ n)) (hp (φ n))).z (κ,Ξ (p (φ n)) (hp (φ n)) κ)
  have hdp(n:ℕ):(d n).p=p (φ n):=(A (p (φ n)) (hp (φ n))).hdp _
  have hdk(n:ℕ):(d n).κ=(κ:ℝ):=(A (p (φ n)) (hp (φ n))).hdk _
  have hdx(n:ℕ):(d n).ξ=ξ (φ n):=(A (p (φ n)) (hp (φ n))).hdx _
  have hdpt:Tendsto (fun n=>(d n).p) atTop atTop:=by
    simpa only [hdp,Function.comp_def] using hpt.comp hφ.tendsto_atTop
  have hdkt:Tendsto (fun n=>(d n).κ) atTop (𝓝 1):=by
    simp only [hdk,hκ]
    exact tendsto_const_nhds
  apply actual_constant_core_family_card_le D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hσ hm.le
    hρ hH hCg hCg hη hM hK hinside hdisj d hdpt hdkt z
    (fun n=>(A (p (φ n)) (hp (φ n))).small _) (fun j n=>v j (φ n)) c
    (fun j n=>(hv1 j (φ n)).continuousOn) (fun j n=>hvb j (φ n)) hcn
  · intro j i r
    have hh:=hconv j i r
    simpa only [ActualLinearBackground.cellScale,hdp,hdk,hdx] using hh
  · intro n i j hij
    have hpot:=sharp_potentials_of_scalar_solution D hb hg (d n) (z n)
      ((hdk n).trans hκ) (hdp n) (Z (φ n)) (hZ (φ n)).1 (hZ (φ n)).2
    calc
      _ = ∫x in D.region,p (φ n)*((Z (φ n)).u x)^(p (φ n)-1)*(v i (φ n) x*v j (φ n) x):=by
        apply setIntegral_congr_fun D.isOpen.measurableSet
        intro x hx
        dsimp only
        rw [(hpot x hx).2]
      _ = 0:=scalar_eigenvectors_weighted_orthogonal D (hp2 (φ n)) (Z (φ n))
        (s i (φ n)) (s j (φ n)) (he i (φ n)) (hst (φ n) i j hij) (hv i (φ n)) (hv j (φ n))

end PlanarArxiv.GroundStateEnergy
