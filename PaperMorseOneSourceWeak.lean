import PaperMorseConstantCoreCount
import PaperMorseMovingCoreTest
import PaperMorseOneModeZeroMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open RadialPower.ProjectionCell RadialPower.ReducedEquations
open GroundStateEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_threshold_source_weak_zero {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))))
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 (1:ℝ)))
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (a:Fin N→E) (ha:∀i,a i∈Ω)
    (hξ:∀i,Tendsto (fun n=>(d n).ξ i) atTop (𝓝 (a i)))
    (w:ℕ→E→ℝ) (W:Fin N→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω))
    (hwb:∀n,∀x∈closure Ω,|w n x|≤M)
    (hW:∀i,ContDiff ℝ 2 (W i)) (hWb:∀i x,|W i x|≤M)
    (hWe:∀i x,-Laplacian.laplacian (W i) x=Real.exp (equalProfile ‖x‖)*W i x)
    (hw:∀i R,TendstoUniformlyOn
      (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y)) (W i) atTop (closedBall 0 R))
    (lam:ℕ→ℝ) (hlam:Tendsto lam atTop (𝓝 (1:ℝ))) :
    ∀ψ:E→ℝ,ContinuousOn ψ (closure Ω)→
      Tendsto (fun n=>∫x in Ω,ψ x*(lam n*((d n).sharpPotentialV (z n) x*w n x)))
        atTop (𝓝 0) := by
  intro ψ hψ
  obtain ⟨B,hB⟩:=hb.isCompact_closure.exists_bound_of_continuousOn hψ
  have hBn:0≤ max B 0:=le_max_right _ _
  have hψb:∀x∈closure Ω,|ψ x|≤ max B 0:=by
    intro x hx
    have hh:|ψ x|≤B:=by simpa only [Real.norm_eq_abs] using hB x hx
    exact hh.trans (le_max_left _ _)
  have htest:∀i R,TendstoUniformlyOn
      (fun n y=>ψ ((d n).ξ i+(d n).cellScale i • y)*
        w n ((d n).ξ i+(d n).cellScale i • y))
      (fun y=>ψ (a i)*W i y) atTop (closedBall 0 R):=by
    intro i
    apply local_uniform_product continuous_const (hW i).continuous
    · exact continuous_test_on_moving_core
        ((hψ (a i) (subset_closure (ha i))).continuousAt
          (mem_of_superset (ho.mem_nhds (ha i)) subset_closure))
        (hξ i) (ActualLinearBackground.cellScale_tendsto hk₀ d hp i)
    · exact hw i
  have ht:=actual_sharp_weighted_mass ho hb hg hholder hα hα1 hJ hk₀ hk hσ hm
    hρ hH hCg hCr hη hMZ hK hinside hdisj d hp hκ (by norm_num) z hz false
    (fun n x=>ψ x*w n x) (fun i y=>ψ (a i)*W i y) (mul_nonneg hBn hM)
    (fun n=>hψ.mul (hwc n)) (fun n x hx=>by
      rw [abs_mul]
      exact mul_le_mul (hψb x hx) (hwb n x hx) (abs_nonneg _) hBn) htest
  have hzint:∀i,(∫y:E,Real.exp (equalProfile ‖y‖)*(ψ (a i)*W i y))=0:=by
    intro i
    have hh:=bounded_one_mode_source_mass_zero (hW i) (hWb i) (hWe i)
    calc
      _=ψ (a i)*(∫y:E,Real.exp (equalProfile ‖y‖)*W i y):=by
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun y=>by ring)
      _=0:=by rw [hh,mul_zero]
  dsimp only at ht
  simp only [Bool.false_eq_true,ite_false,scalar_limit_weight_eq,hzint,Finset.sum_const_zero] at ht
  have hfull:=hlam.mul ht
  simp only [mul_zero] at hfull
  apply hfull.congr
  intro n
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by ring)

end PlanarArxiv.Construction
