import PaperMorseLocalSpectralBlowup
import PaperMorseSelectedCoefficient
import PaperMorseEigenfunctionNormalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction RadialPower.ProjectionWeak
open RadialPower.Matching RadialPower.ReducedEquations RadialPower.ProjectedLinear RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane

theorem scalar_bubble_potential_smooth :
    ContDiff ℝ 1 (fun y:E=>Real.exp (RadialShooting.equalProfile ‖y‖)) := by
  have hn:ContDiff ℝ 1 (fun y:E=>(8:ℝ)+‖y‖^2):=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hh:ContDiff ℝ 1 (fun y:E=>(64:ℝ)/(8+‖y‖^2)^2):=
    contDiff_const.div (hn.pow 2) (fun y=>by positivity)
  simpa only [RadialShooting.equalProfile_exp] using hh

/-- Genuine energy eigenvectors of the same selected scalar construction
admit actual normalized physical representatives and a spectral bubble limit.
The potential convergence, local bounds and classical equations are derived.
Nonvanishing at this particular core is deliberately not asserted. -/
theorem actual_selected_scalar_spectral_blowup (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (hin:SelectedInnerScale A Ξ)
    (hρ:0<ρ) (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    (s:ℕ→Energy D.isOpen) (mu:ℕ→ℝ) (hmu:∀n,1 < mu n)
    (he:∀n,weightU D (Z n) (hp2 n) (s n)=mu n • s n) (hs:∀n,s n≠0)
    (i:Fin N) :
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let ξ:=fun n=>(Ξ (p n) (hp n) κ:Fin N→E) i
    let δ:=fun n=>Real.exp (-(p n*concentrationRate κ+
      (((A (p n) (hp n)).d (κ,Ξ (p n) (hp n) κ)).z i).1))
    ∃v:ℕ→E→ℝ,
      (∀n,∃B:ℝ,0<B ∧v n=ᵐ[volume.restrict D.region](fun x=>B⁻¹*j (s n) x)) ∧
      (∀n,(∀x∈closure D.region,|v n x|≤1) ∧∃x∈D.region,|v n x|=1) ∧
      ∃lam∈Icc (0:ℝ) 1,∃U:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧
        Tendsto (fun n=>(mu (φ n))⁻¹) atTop (𝓝 lam) ∧ContDiff ℝ 2 U ∧
        (∀y,|U y|≤1) ∧
        (∀y,-Laplacian.laplacian U y=lam*(Real.exp (RadialShooting.equalProfile ‖y‖)*U y)) ∧
        ∀R:ℝ,TendstoUniformlyOn (fun n y=>v (φ n) (ξ (φ n)+δ (φ n)•y)) U atTop (closedBall 0 R) ∧
          TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>v (φ n) (ξ (φ n)+δ (φ n)•y)))
            (fderiv ℝ U) atTop (closedBall 0 R) := by
  intro j ξ δ
  choose B hB v hv hv1 hv2 hv0 hvw hve hvb hvm using
    (fun n=>scalar_eigenfunction_sup_normalization D hg (hp2 n) (Z n) (s n)
      (ne_of_gt (zero_lt_one.trans (hmu n))) (he n) (hs n))
  have hmi:∀n,(mu n)⁻¹∈Icc (0:ℝ) 1:=fun n=>
    ⟨inv_nonneg.mpr (zero_lt_one.trans (hmu n)).le,inv_le_one_of_one_le₀ (hmu n).le⟩
  obtain ⟨lam,hlam,τ,hτ,hmt⟩:=isCompact_Icc.tendsto_subseq hmi
  have hδt:Tendsto δ atTop (𝓝 0):=
    (hin.path_scales hp hpt (fun _=>κ)
      (by simpa only[hκ] using (tendsto_const_nhds:Tendsto (fun _ :ℕ=>(1:ℝ)) atTop (𝓝 1)))
      zero_lt_one i).1
  have hball:∀n,ball (ξ n) ρ⊆D.region:=fun n=>
    (ball_subset_ball (by linarith : ρ≤4*ρ)).trans
      (hinside _ (Ξ (p n) (hp n) κ).property i)
  let a:=fun n x=>p n*((Z n).u x)^(p n-1)
  have ha:∀n,ContinuousOn (a n) D.region:=fun n=>
    (((Z n).continuous_u.mono subset_closure).rpow_const
      (fun _ _=>Or.inr (by linarith [hp2 n]))).const_mul (p n)
  have hc:=hin.scalar_coefficient_uniform hp hpt κ hκ i (fun n=>(Z n).u)
    (fun n x hx=>((Z n).positive_u x hx).le) (fun n=>(hZ n).mono subset_closure)
  have hc':∀R:ℝ,TendstoUniformlyOn (fun n y=>(δ n)^2*a n (ξ n+δ n•y))
      (fun y=>Real.exp (RadialShooting.equalProfile ‖y‖)) atTop (closedBall 0 R):=by
    intro R
    convert! hc R using 1
    ext n y
    dsimp only[a,δ,ξ]
    ring
  obtain ⟨U,φ,hφ,hU,hUb,hUe,hL⟩:=scalar_local_spectral_blowup hρ
    (fun n=>v (τ n)) (fun n=>a (τ n)) (fun n=>ξ (τ n)) (fun n=>δ (τ n))
    (fun n=>(mu (τ n))⁻¹) (fun _=>Real.exp_pos _) (hδt.comp hτ.tendsto_atTop)
    (fun n=>hmi (τ n)) hmt (fun n=>hball (τ n)) (fun n=>hv2 (τ n))
    (fun n=>ha (τ n)) (fun n=>hve (τ n))
    (fun n x hx=>hvb (τ n) x (subset_closure hx)) scalar_bubble_potential_smooth
    (fun R=>(hc' R).seq_tendstoUniformlyOn τ hτ.tendsto_atTop)
  exact ⟨v,fun n=>⟨B n,hB n,hv n⟩,fun n=>⟨hvb n,hvm n⟩,
    lam,hlam,U,τ∘φ,hτ.comp hφ,hmt.comp hφ.tendsto_atTop,hU,hUb,hUe,hL⟩

end PlanarArxiv.GroundStateEnergy
