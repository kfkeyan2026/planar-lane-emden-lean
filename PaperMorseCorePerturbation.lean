import PaperMorseSharpPotentialMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual corrected and projected potentials have the same limit against
arbitrary uniformly bounded varying continuous tests. -/
theorem actual_sharp_core_test_difference_zero {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (i:Fin N) (side:Bool) (w:ℕ→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω)) (hwb:∀ᶠn in atTop,∀x∈ball ((d n).ξ i) (3*ρ),|w n x|≤M) :
    let q:=fun n=>if side then (d n).sharpPotentialU (z n) else (d n).sharpPotentialV (z n)
    let q₀:=fun n=>if side then (d n).potentialU else (d n).potentialV
    Tendsto (fun n=>(∫x in ball ((d n).ξ i) (3*ρ),q n x*w n x)-(∫x in ball ((d n).ξ i) (3*ρ),q₀ n x*w n x)) atTop (𝓝 0) := by
  intro q q₀
  have hcore(n:ℕ):ball ((d n).ξ i) (3*ρ)⊆Ω:=
    (ball_subset_ball (by linarith)).trans (hinside (d n).ξ (d n).hξ i)
  let f:=fun n x=>|(d n).sharpPotentialU (z n) x-(d n).potentialU x|+
    |(d n).sharpPotentialV (z n) x-(d n).potentialV x|
  have hqc(n:ℕ):ContinuousOn (q n) (closure Ω):=by
    cases side
    · exact (d n).sharpPotentialV_continuous (z n)
    · exact (d n).sharpPotentialU_continuous (z n)
  have hq₀c(n:ℕ):ContinuousOn (q₀ n) (closure Ω):=by
    cases side
    · exact (d n).potentials_continuous.2
    · exact (d n).potentials_continuous.1
  have hqi(n:ℕ):IntegrableOn (fun x=>q n x*w n x) (ball ((d n).ξ i) (3*ρ)):=
    (((hqc n).mul (hwc n)).integrableOn_compact hb.isCompact_closure).mono_set ((hcore n).trans subset_closure)
  have hq₀i(n:ℕ):IntegrableOn (fun x=>q₀ n x*w n x) (ball ((d n).ξ i) (3*ρ)):=
    (((hq₀c n).mul (hwc n)).integrableOn_compact hb.isCompact_closure).mono_set ((hcore n).trans subset_closure)
  have hfi(n:ℕ):IntegrableOn (f n) Ω:=
    (((((d n).sharpPotentialU_continuous (z n)).sub (d n).potentials_continuous.1).abs.add
      (((d n).sharpPotentialV_continuous (z n)).sub (d n).potentials_continuous.2).abs
      ).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hnorm:∀ᶠn in atTop,
      ‖(∫x in ball ((d n).ξ i) (3*ρ),q n x*w n x)-
        (∫x in ball ((d n).ξ i) (3*ρ),q₀ n x*w n x)‖≤M*(∫x in Ω,f n x):=by
    filter_upwards [hwb] with n hn
    have hlocal:‖(∫x in ball ((d n).ξ i) (3*ρ),q n x*w n x)-
        (∫x in ball ((d n).ξ i) (3*ρ),q₀ n x*w n x)‖≤
          M*(∫x in ball ((d n).ξ i) (3*ρ),f n x):=by
      rw [←integral_sub (hqi n) (hq₀i n),←integral_const_mul]
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_ae ((hqi n).sub (hq₀i n)).norm (((hfi n).mono_set (hcore n)).const_mul M)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp only [Pi.sub_apply,←sub_mul,Real.norm_eq_abs,abs_mul]
      have hdiff:|q n x-q₀ n x|≤f n x:=by
        cases side
        · exact le_add_of_nonneg_left (abs_nonneg _)
        · exact le_add_of_nonneg_right (abs_nonneg _)
      exact (mul_le_mul hdiff (hn x hx) (abs_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (mul_comm _ _)
    exact hlocal.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hfi n) (ae_of_all _ (fun x=>add_nonneg (abs_nonneg _) (abs_nonneg _)))
        (ae_of_all _ (fun _ hx=>hcore n hx))) hM)
  obtain ⟨P,C,_hP,hC,hbound⟩:=uniform_actual_sharp_potential_L1 ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside
  have hsmall:∀ᶠn in atTop,‖(∫x in ball ((d n).ξ i) (3*ρ),q n x*w n x)-(∫x in ball ((d n).ξ i) (3*ρ),q₀ n x*w n x)‖≤
      (M*C)*((d n).p*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η):=by
    filter_upwards [hp.eventually_ge_atTop P,hnorm] with n hn hnormn
    have hh:=(hbound (d n) hn (z n) (hz n)).2
    exact hnormn.trans ((mul_le_mul_of_nonneg_left hh hM).trans_eq (by ring))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) hsmall
  simpa only [mul_zero] using
    (concentration_error_times_p_tendsto hk₀ hk hη (fun n=>(d n).p) (fun n=>(d n).κ)
      hp (fun n=>(d n).hκ)).const_mul (M*C)

end PlanarArxiv.Construction
