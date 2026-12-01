import PaperMorseActualSpectralBlowup
import PaperMorseActualScalarCapture
import PaperMorseOneFamilyBlowup
import PaperMorseActualNoDilation
import PaperMorseActualTranslationCount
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

/-- Common physical representatives and translation coefficients for the same actual
threshold spectral family. All weak equations, energy representative identities,
normalizations and global Gram orthogonality are retained for tangent testing. -/
theorem actual_one_parameter_common_witnesses (D:Domain)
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
    (hmut:∀j,Tendsto (fun n=>(mu j n)⁻¹) atTop (𝓝 1))
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let ξ:=fun n=>(Ξ (p n) (hp n) κ:Fin N→E)
    let δ:=fun n i=>Real.exp (-(p n*concentrationRate κ+
      (((A (p n) (hp n)).d (κ,Ξ (p n) (hp n) κ)).z i).1))
    ∃v:Fin dM→ℕ→E→ℝ,∃B:Fin dM→ℕ→ℝ,
      (∀j n,0<B j n) ∧
      (∀jM n,v jM n=ᵐ[volume.restrict D.region](fun x=>(B jM n)⁻¹*j (s jM n) x)) ∧
      (∀j n,ContDiffOn ℝ 1 (v j n) (closure D.region)) ∧
      (∀j n,ContDiffOn ℝ 2 (v j n) D.region) ∧
      (∀j n,EqOn (v j n) 0 (frontier D.region)) ∧
      (∀j n,ProjectionWeak.IsH01Poisson D.region
        (fun x=>(mu j n)⁻¹*(p n*((Z n).u x)^(p n-1)*v j n x)) (v j n)) ∧
      (∀j n x,x∈D.region→-Laplacian.laplacian (v j n) x=
        (mu j n)⁻¹*(p n*((Z n).u x)^(p n-1)*v j n x)) ∧
      (∀j n,∀x∈closure D.region,|v j n x|≤1) ∧
      (∀j n,∃x∈D.region,|v j n x|=1) ∧
      ∃ψ:ℕ→ℕ,StrictMono ψ ∧∃a0∈K,
        (∀i,Tendsto (fun n=>ξ (ψ n) i) atTop (𝓝 (a0 i))) ∧
        ∃c:Fin dM→Fin N→E,
          (∀j,∃i,c j i≠0) ∧
          (∀i j,i≠j→translationCoreGram (c i) (c j)=0) ∧
          (∀j,Tendsto (fun n=>(mu j (ψ n))⁻¹) atTop (𝓝 1)) ∧
          (∀j i R,TendstoUniformlyOn
            (fun n y=>v j (ψ n) (ξ (ψ n) i+δ (ψ n) i • y))
            (bubbleTranslation (c j i)) atTop (closedBall 0 R)) ∧
          ∀j i,Tendsto (fun n=>p (ψ n)*
            ∫x in ball (ξ (ψ n) i) (3*ρ),
              (p (ψ n)*((Z (ψ n)).u x)^(p (ψ n)-1))*v j (ψ n) x)
            atTop (𝓝 0) := by
  intro j ξ δ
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
  obtain ⟨φ,hφ,U,hUn,hU,hconv⟩:=finite_one_parameter_core_limits hρ hb0 v a ξ δ
    (fun j n=>(mu j n)⁻¹) (fun _ _=>Real.exp_pos _) hδt hmi hmut hball hv2 ha hve
    (fun j n x hx=>hvb j n x (subset_closure hx)) scalar_bubble_potential_smooth hc hcap
  obtain ⟨a0,ha0,τ,hτ,hξt⟩:=hK.tendsto_subseq (fun n=>(Ξ (p (φ n)) (hp (φ n)) κ).property)
  let ψ:=φ ∘ τ
  have hψ:StrictMono ψ:=hφ.comp hτ
  let d:ℕ→ActualLinearBackground D.isOpen hb hg k₀ k₁ ρ H Cg Cg m K:=
    fun n=>(A (p (ψ n)) (hp (ψ n))).d (κ,Ξ (p (ψ n)) (hp (ψ n)) κ)
  let z:ℕ→(closure D.region →ᵇ ℝ)×(closure D.region →ᵇ ℝ):=
    fun n=>(A (p (ψ n)) (hp (ψ n))).z (κ,Ξ (p (ψ n)) (hp (ψ n)) κ)
  have hdp(n:ℕ):(d n).p=p (ψ n):=(A (p (ψ n)) (hp (ψ n))).hdp _
  have hdk(n:ℕ):(d n).κ=(κ:ℝ):=(A (p (ψ n)) (hp (ψ n))).hdk _
  have hdx(n:ℕ):(d n).ξ=ξ (ψ n):=(A (p (ψ n)) (hp (ψ n))).hdx _
  have hdpt:Tendsto (fun n=>(d n).p) atTop atTop:=by
    simpa only [hdp,Function.comp_def] using hpt.comp hψ.tendsto_atTop
  have hdkt:Tendsto (fun n=>(d n).κ) atTop (𝓝 1):=by
    simp only [hdk,hκ]
    exact tendsto_const_nhds
  have hpot:∀n x,x∈D.region→
      (d n).sharpPotentialU (z n) x=p (ψ n)*((Z (ψ n)).u x)^(p (ψ n)-1) ∧
      (d n).sharpPotentialV (z n) x=p (ψ n)*((Z (ψ n)).u x)^(p (ψ n)-1):=fun n=>
    sharp_potentials_of_scalar_solution D hb hg (d n) (z n)
      ((hdk n).trans hκ) (hdp n) (Z (ψ n)) (hZ (ψ n)).1 (hZ (ψ n)).2
  have hsame:∀n,EqOn ((d n).sharpPotentialU (z n)) ((d n).sharpPotentialV (z n)) D.region:=
    fun n x hx=>(hpot n x hx).1.trans (hpot n x hx).2.symm
  have hweak(j:Fin dM)(n:ℕ):RadialPower.ProjectionWeak.IsH01Poisson D.region
      (fun x=>(mu j (ψ n))⁻¹*((d n).sharpPotentialV (z n) x*v j (ψ n) x)) (v j (ψ n)):=by
    apply RadialPower.ProjectedLinear.isH01Poisson_source_congr D.isOpen (hvw j (ψ n))
    intro x hx
    dsimp only
    rw [(hpot n x hx).2]
  have heq(j:Fin dM)(n:ℕ)(x:E)(hx:x∈D.region):
      -Laplacian.laplacian (v j (ψ n)) x=(mu j (ψ n))⁻¹*((d n).sharpPotentialV (z n) x*v j (ψ n) x):=by
    rw [(hpot n x hx).2]
    exact hve j (ψ n) x hx
  have hlocal(j:Fin dM)(i:Fin N)(r:ℝ):TendstoUniformlyOn
      (fun n y=>v j (ψ n) ((d n).ξ i+(d n).cellScale i • y)) (U j i) atTop (closedBall 0 r):=by
    have hscale(n:ℕ):(d n).cellScale i=δ (ψ n) i:=by
      dsimp only [ActualLinearBackground.cellScale]
      rw [hdp,hdk]
    simpa only [hscale,hdx,ψ,Function.comp_def] using
      (hconv j i r).seq_tendstoUniformlyOn τ hτ.tendsto_atTop
  have hcent(i:Fin N):Tendsto (fun n=>(d n).ξ i) atTop (𝓝 (a0 i)):=by
    simpa only [hdx,ξ,ψ,Function.comp_def] using tendsto_pi_nhds.mp hξt i
  have hex(j:Fin dM):∃c:Fin N→E,
      (∀i y,U j i y=bubbleTranslation (c i) y) ∧
      ∀i,Tendsto (fun n=>(d n).p*∫x in ball ((d n).ξ i) (3*ρ),
        (d n).sharpPotentialV (z n) x*v j (ψ n) x) atTop (𝓝 0):=by
    have hh:=actual_threshold_no_dilation D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hσ hm.le
      hρ hH hCg hCg hη hM hK hinside hsep d hdpt hdkt z
      (fun n=>(A (p (ψ n)) (hp (ψ n))).small _) a0 ha0 hcent
      (fun n=>v j (ψ n)) (U j) zero_le_one (fun n=>(hv1 j (ψ n)).continuousOn)
      (fun n=>hvb j (ψ n)) (fun i=>(hU j i).1) (fun i=>(hU j i).2.1)
      (fun i=>(hU j i).2.2) (hlocal j) (fun n=>(mu j (ψ n))⁻¹)
      ((hmut j).comp hψ.tendsto_atTop)
      (fun n=>by rw [abs_of_nonneg (hmi j (ψ n)).1]; exact (hmi j (ψ n)).2)
      (hweak j) (fun n=>(hdk n).trans hκ) (fun n=>hv2 j (ψ n)) (heq j) hsame
    exact hh
  choose c hmode hmass using hex
  have hcn:∀j,∃i,c j i≠0:=by
    intro j
    obtain ⟨i,hi⟩:=hUn j
    refine ⟨i,fun hz=>hi ?_⟩
    funext y
    simp only [hmode j i y,hz,bubbleTranslation,map_zero]
  have hgram:=(actual_translation_core_family_card_le D.isOpen hb hg hholder hα hα1 hJ hk₀ hk hσ hm.le
    hρ hH hCg hCg hη hM hK hinside hdisj d hdpt hdkt z
    (fun n=>(A (p (ψ n)) (hp (ψ n))).small _) (fun j n=>v j (ψ n)) c
    (fun j n=>(hv1 j (ψ n)).continuousOn) (fun j n=>hvb j (ψ n)) hcn (by
    intro j i r
    have heU:U j i=bubbleTranslation (c j i):=funext (hmode j i)
    rw [←heU]
    exact hlocal j i r) (by
    intro n i j hij
    calc
      _ = ∫x in D.region,p (ψ n)*((Z (ψ n)).u x)^(p (ψ n)-1)*(v i (ψ n) x*v j (ψ n) x):=by
        apply setIntegral_congr_fun D.isOpen.measurableSet
        intro x hx
        dsimp only
        rw [(hpot n x hx).2]
      _ = 0:=scalar_eigenvectors_weighted_orthogonal D (hp2 (ψ n)) (Z (ψ n))
        (s i (ψ n)) (s j (ψ n)) (he i (ψ n)) (hst (ψ n) i j hij) (hv i (ψ n)) (hv j (ψ n)))).1
  refine ⟨v,B,hB,hv,hv1,hv2,hv0,hvw,hve,hvb,hvm,ψ,hψ,a0,ha0,?_,c,hcn,hgram,
    fun j=>(hmut j).comp hψ.tendsto_atTop,?_,?_⟩
  · intro i
    simpa only [hdx] using hcent i
  · intro j i R
    have heU:U j i=bubbleTranslation (c j i):=funext (hmode j i)
    have hh:=hlocal j i R
    rw [heU] at hh
    have hscale(n:ℕ):(d n).cellScale i=δ (ψ n) i:=by
      dsimp only [ActualLinearBackground.cellScale]
      rw [hdp,hdk]
    simpa only [hscale,hdx] using hh
  · intro j i
    have heint(n:ℕ):
        (∫x in ball ((d n).ξ i) (3*ρ),(d n).sharpPotentialV (z n) x*v j (ψ n) x)=
        ∫x in ball (ξ (ψ n) i) (3*ρ),
          (p (ψ n)*((Z (ψ n)).u x)^(p (ψ n)-1))*v j (ψ n) x:=by
      rw [hdx]
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only
      have hxΩ:x∈D.region:=hinside _ (d n).hξ i
        ((ball_subset_ball (by linarith : 3*ρ≤4*ρ)) (by simpa only [hdx] using hx))
      rw [(hpot n x hxΩ).2]
    simpa only [hdp,heint] using hmass j i

end PlanarArxiv.GroundStateEnergy
